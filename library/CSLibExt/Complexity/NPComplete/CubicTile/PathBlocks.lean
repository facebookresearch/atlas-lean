/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.List.Nodup

/-!
# Paths and neutral fillers

Each site uses a five-vertex path with three possible contacts at positions
zero, two and four. Every unused position, including the two odd positions,
attaches to a nine-vertex filler. A six-vertex separator follows the group.
Three more sixes compensate for each pair of contacts. A parity bit from
the preceding groups records an unpaired contact.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicTile

/-- For each even position the page of its contact, or `none` for a free slot.
The final bit is the parity of the preceding contact count. -/
structure Shape where
  /-- Contact at the start of the path. -/
  first : Option Bool
  /-- Contact at the center. -/
  center : Option Bool
  /-- Contact at the end. -/
  last : Option Bool
  /-- Whether the preceding groups have an odd total contact count. -/
  carry : Bool

namespace Shape

/-- Page of contact number zero, one or two. -/
def page (s : Shape) : ℕ → Option Bool
  | 0 => s.first
  | 1 => s.center
  | 2 => s.last
  | _ => none

/-- Number of occupied positions. -/
def degree (s : Shape) :=
  s.first.isSome.toNat + s.center.isSome.toNat + s.last.isSome.toNat

/-- Parity after including this site. -/
def next (s : Shape) : ℕ := (s.carry.toNat + s.degree) % 2

/-- Length of this group, including its separator and compensating sixes. -/
def size (s : Shape) : ℕ := 56 + 9 * s.carry.toNat - 9 * s.next

/-- Number of vertices preceding the path. -/
def start (s : Shape) : ℕ := if s.first.isSome then 9 else 18

/-- Position in the group of the even path slot with zero-based index `i` below three. -/
def contact (s : Shape) (i : ℕ) := s.start + 2 * i

/-- Positions and pages of the occupied even slots, relative to the group. -/
def arms (s : Shape) : List (ℕ × Bool) :=
  (List.range 3).filterMap fun i => (s.page i).map fun p => (s.contact i, p)

/-- Nine consecutive positions beginning at `u`, attached from offset one to `a` on page
`p`. A chord joins the ends of each of the three disjoint consecutive triples. -/
def nine (u a : ℕ) (p : Bool) : List (ℕ × ℕ × Bool) :=
  [(u, u + 2, !p), (u + 3, u + 5, p), (u + 4, u + 7, !p), (u + 6, u + 8, p),
    (min (u + 1) a, max (u + 1) a, p)]

/-- Six consecutive positions beginning at `u`, matched in two triangles
with their middle vertices joined on the lower page. -/
def six (u : ℕ) : List (ℕ × ℕ × Bool) :=
  [(u, u + 2, true), (u + 1, u + 4, false), (u + 3, u + 5, true)]

/-- Increasing pairs of matched vertices with their page, inside one group. The attachments
on each side use the page opposite the outermost contact if it is occupied, and the upper
page otherwise. The vertex at offset one in each group of nine attaches to the path. -/
def chords (s : Shape) : List (ℕ × ℕ × Bool) :=
  let k := s.start
  let l := !s.first.getD false
  let r := !s.last.getD false
  let t := k + 5 + (if s.last.isSome then 0 else 9)
  let u := t + 9 + (if s.center.isSome then 0 else 9)
  nine 0 (k + 1) l ++
  (if s.first.isSome then [] else nine 9 k l) ++
  (if s.last.isSome then [] else nine (k + 5) (k + 4) r) ++
  nine t (k + 3) r ++
  (if s.center.isSome then [] else nine (t + 9) (k + 2) r) ++
  (List.range (1 + 3 * ((s.degree + s.carry.toNat) / 2))).flatMap fun i => six (u + 6 * i)

private def pages : List (Option Bool) := [none, some false, some true]

private def shapes : List Shape :=
  pages.flatMap fun x => pages.flatMap fun y => pages.flatMap fun z =>
    [⟨x, y, z, false⟩, ⟨x, y, z, true⟩]

private theorem mem_shapes (s : Shape) : s ∈ shapes := by
  have h (p : Option Bool) : p ∈ pages := by
    rcases p with _ | (_ | _) <;> decide
  obtain ⟨x, y, z, c⟩ := s
  refine List.mem_flatMap.mpr ⟨x, h x, List.mem_flatMap.mpr ⟨y, h y,
    List.mem_flatMap.mpr ⟨z, h z, ?_⟩⟩⟩
  cases c <;> simp

/-- In every group the length is between 47 and 65 and every possible contact
is strictly inside the group, before the final six. -/
theorem bounds (s : Shape) : 47 ≤ s.size ∧ s.size ≤ 65 ∧
    ∀ i < 3, 0 < s.contact i ∧ s.contact i + 6 < s.size := by
  have h : s.next < 2 := Nat.mod_lt _ (by decide)
  have hc : s.carry.toNat ≤ 1 := by cases s.carry <;> decide
  unfold size contact start
  split <;> exact ⟨by omega, by omega, fun i hi => by omega⟩

variable {s : Shape} {a b c d : ℕ} {p q : Bool}

/-- A contact is listed exactly when its slot has the indicated page. -/
theorem mem_arms : (a, p) ∈ s.arms ↔ ∃ i < 3, s.page i = some p ∧ s.contact i = a := by
  rw [arms, List.mem_filterMap]
  simp [Option.map_eq_some_iff]

/-- List of matched endpoints followed by the positions of the contacts. -/
def ends (s : Shape) : List ℕ :=
  s.chords.map Prod.fst ++ s.chords.map (fun e => e.2.1) ++ s.arms.map Prod.fst

/-- Each vertex occurs exactly once, as an end of a chord or as a contact. -/
theorem ends_perm (s : Shape) : s.ends.Perm (List.range s.size) := by
  have h : shapes.all (fun t => decide (t.ends.Perm (List.range t.size))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h s (mem_shapes s))

private def separated (s : Shape) (e : ℕ × ℕ × Bool) : Bool :=
  let (a, b, p) := e
  a + 1 < b && b < s.size && b + 1 < s.size + a &&
  (s.arms.all fun f => f.2 != p || f.1 < a || b < f.1) &&
  (s.chords.all fun f => f.2.2 != p || f.1 ≤ a || b ≤ f.1 || f.2.1 ≤ b)

private theorem separation (h : (a, b, p) ∈ s.chords) :
    a + 1 < b ∧ b < s.size ∧ b + 1 < s.size + a ∧
    (∀ f ∈ s.arms, f.2 = p → f.1 < a ∨ b < f.1) ∧
    ∀ f ∈ s.chords, f.2.2 = p → a < f.1 → f.1 < b → f.2.1 ≤ b := by
  have ht : shapes.all (fun t => t.chords.all (separated t)) = true := by decide +kernel
  have hh := List.all_eq_true.mp (List.all_eq_true.mp ht s (mem_shapes s)) _ h
  simp only [separated, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne,
    decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩ := hh
  refine ⟨ha, hb, hc, fun f hf hp => ?_, fun f hf hp hl hm => ?_⟩
  · exact (hd f hf).imp_left (fun h => h.resolve_left (not_not.mpr hp))
  · specialize he f hf
    grind

/-- Every chord has increasing endpoints within the group. The endpoints
are neither consecutive nor the two ends of the group. -/
theorem chord_bounds (h : (a, b, p) ∈ s.chords) :
    a + 1 < b ∧ b < s.size ∧ b + 1 < s.size + a :=
  ⟨(separation h).1, (separation h).2.1, (separation h).2.2.1⟩

/-- An occupied contact on the same page as a chord is strictly outside it. -/
theorem outside (h : (a, b, p) ∈ s.chords) (ha : (c, p) ∈ s.arms) :
    c < a ∨ b < c :=
  (separation h).2.2.2.1 _ ha rfl

/-- Two same-page chords beginning in strictly increasing order cannot alternate. -/
theorem nested (h : (a, b, p) ∈ s.chords) (h' : (c, d, p) ∈ s.chords)
    (hl : a < c) (hm : c < b) : d ≤ b :=
  (separation h).2.2.2.2 _ h' rfl hl hm

/-- In the last separator the two upper chords abut the cut after offset two. -/
theorem cut (s : Shape) :
    (s.size - 6, s.size - 4, true) ∈ s.chords ∧ (s.size - 3, s.size - 1, true) ∈ s.chords := by
  have h : shapes.all (fun t => t.chords.contains (t.size - 6, t.size - 4, true) &&
      t.chords.contains (t.size - 3, t.size - 1, true)) = true := by decide +kernel
  simpa using List.all_eq_true.mp h s (mem_shapes s)

/-- Local chord incidence, with either orientation allowed. -/
def Pair (s : Shape) (p : Bool) (a b : ℕ) :=
  (a, b, p) ∈ s.chords ∨ (b, a, p) ∈ s.chords

/-- Every position of a group belongs to an internal chord or to a contact. -/
theorem covers (ha : a < s.size) :
    (∃ p b, s.Pair p a b) ∨ ∃ p, (a, p) ∈ s.arms := by
  have hm := s.ends_perm.symm.subset (List.mem_range.mpr ha)
  simp only [ends, List.mem_append, List.mem_map] at hm
  rcases hm with (⟨⟨u, v, p⟩, h, rfl⟩ | ⟨⟨u, v, p⟩, h, rfl⟩) | ⟨⟨u, p⟩, h, rfl⟩
  · exact .inl ⟨p, v, .inl h⟩
  · exact .inl ⟨p, u, .inr h⟩
  · exact .inr ⟨p, h⟩

private theorem ends_nodup (s : Shape) : s.ends.Nodup :=
  s.ends_perm.nodup_iff.mpr List.nodup_range

/-- A chord endpoint cannot also be a contact, even on the opposite page. -/
theorem Pair.not_arm (h : s.Pair p a b) (q : Bool) : (a, q) ∉ s.arms := by
  intro ha
  have hd := (List.nodup_append.mp (ends_nodup s)).2.2
  apply hd a _ a (List.mem_map.mpr ⟨_, ha, rfl⟩) rfl
  rcases h with h | h
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, h, rfl⟩)

/-- The local chord partner and page are unique by the endpoint permutation
and `List.inj_on_of_nodup_map`. -/
theorem Pair.unique (h : s.Pair p a b) (h' : s.Pair q a c) : p = q ∧ b = c := by
  have hd := (List.nodup_append.mp (ends_nodup s)).1
  obtain ⟨hl, hr, hx⟩ := List.nodup_append.mp hd
  rcases h with h | h <;> rcases h' with h' | h'
  · have := List.inj_on_of_nodup_map hl h h' rfl
    exact ⟨congrArg (fun e => e.2.2) this, congrArg (fun e => e.2.1) this⟩
  · exact (hx a (List.mem_map.mpr ⟨_, h, rfl⟩) a (List.mem_map.mpr ⟨_, h', rfl⟩) rfl).elim
  · exact (hx a (List.mem_map.mpr ⟨_, h', rfl⟩) a (List.mem_map.mpr ⟨_, h, rfl⟩) rfl).elim
  · have := List.inj_on_of_nodup_map hr h h' rfl
    exact ⟨congrArg (fun e => e.2.2) this, congrArg Prod.fst this⟩

/-- A selection inside this group respects the path and all local chords. -/
def Free (s : Shape) (t : Finset ℕ) : Prop :=
  (∀ a ∈ t, a < s.size ∧ a + 1 ∉ t) ∧
  ∀ a b p, (a, b, p) ∈ s.chords → a ∈ t → b ∉ t

/-- Neutral score, with one vertex per filler triangle and two on the path. -/
def score (s : Shape) := (s.size - 5) / 3 + 2

/-- The neutral score is 19 per site with a correction for the change of
parity. The correction cancels at consecutive sites. -/
theorem score_eq (s : Shape) : s.score + 3 * s.next = 19 + 3 * s.carry.toNat := by
  have h : s.next < 2 := Nat.mod_lt _ (by decide)
  unfold score size
  omega

-- Consecutive triples before the path start at 3i. The path introduces a
-- five-position gap in this sequence of triangles.
private def base (s : Shape) (i : ℕ) := if 3 * i < s.start then 3 * i else 3 * i + 5

private theorem triangles (s : Shape) (i : ℕ) (hi : i < (s.size - 5) / 3) :
    ∃ p, (s.base i, s.base i + 2, p) ∈ s.chords := by
  have h : shapes.all (fun t => (List.range ((t.size - 5) / 3)).all fun j =>
      t.chords.contains (t.base j, t.base j + 2, false) ||
      t.chords.contains (t.base j, t.base j + 2, true)) = true := by
    decide +kernel
  have he := List.all_eq_true.mp (List.all_eq_true.mp h s (mem_shapes s)) i
    (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true, List.contains_iff_mem] at he
  exact he.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)

private def bucket (s : Shape) (i a : ℕ) : ℕ :=
  if a < s.start then a / 3
  else if a < s.start + 5 then
    (s.size - 5) / 3 + (a - s.start - (if s.contact i < a then 1 else 0)) / 2
  else (a - 5) / 3

private theorem size_mod (s : Shape) : (s.size - 5) % 3 = 0 := by
  have : s.next < 2 := Nat.mod_lt _ (by decide)
  unfold size
  omega

private theorem bucket_lt {i : ℕ} (hi : i < 3) (ha : a < s.size) (hn : a ≠ s.contact i) :
    s.bucket i a < s.score := by
  have := s.bounds.1
  have := s.size_mod
  unfold bucket score
  unfold contact at *
  unfold start at *
  split_ifs at * <;> omega

private theorem bucket_pair {i : ℕ} (hi : i < 3) (hab : a < b) (hb : b < s.size)
    (ha' : a ≠ s.contact i) (hb' : b ≠ s.contact i) (he : s.bucket i a = s.bucket i b) :
    b = a + 1 ∨ ∃ p, (a, b, p) ∈ s.chords := by
  by_cases hadj : b = a + 1
  · exact .inl hadj
  have hsize := s.bounds.1
  have hmod := s.size_mod
  have htri : ∃ j < (s.size - 5) / 3, s.base j = a ∧ b = a + 2 := by
    by_cases hl : a < s.start
    · refine ⟨a / 3, ?_⟩
      unfold bucket at he
      unfold base
      unfold contact at *
      unfold start at *
      split_ifs at * <;> omega
    · refine ⟨(a - 5) / 3, ?_⟩
      unfold bucket at he
      unfold base
      unfold contact at *
      unfold start at *
      split_ifs at * <;> omega
  obtain ⟨j, hj, rfl, rfl⟩ := htri
  exact .inr (s.triangles j hj)

variable {t : Finset ℕ}

/-- Missing any one of the three contacts leaves at most the neutral score.
Use `Finset.card_le_card_of_injOn` on the filler triangles and two pairs obtained
by removing that contact from the path. -/
theorem Free.missing (h : s.Free t) {i : ℕ} (hi : i < 3) (hm : s.contact i ∉ t) :
    t.card ≤ s.score := by
  have hn (a) (ha : a ∈ t) : a ≠ s.contact i := fun he => hm (he ▸ ha)
  have hne (a) (ha : a ∈ t) (b) (hb : b ∈ t) (hab : a < b)
      (he : s.bucket i a = s.bucket i b) : False := by
    rcases bucket_pair hi hab (h.1 _ hb).1 (hn _ ha) (hn _ hb) he with rfl | ⟨p, hp⟩
    · exact (h.1 _ ha).2 hb
    · exact h.2 _ _ _ hp ha hb
  refine (Finset.card_le_card_of_injOn (s.bucket i) (t := Finset.range s.score) ?_ ?_).trans
    (Finset.card_range _).le
  · exact fun a ha => Finset.mem_range.mpr (bucket_lt hi (h.1 a ha).1 (hn a ha))
  · intro a ha b hb he
    exact le_antisymm (le_of_not_gt (fun h => hne b hb a ha h he.symm))
      (le_of_not_gt (fun h => hne a ha b hb h he))

/-- A path and its fillers allow at most one more than the neutral score. -/
theorem Free.bound (h : s.Free t) : t.card ≤ s.score + 1 := by
  by_cases hm : s.contact 0 ∈ t
  · let u := t.erase (s.contact 0)
    have hs : u ⊆ t := Finset.erase_subset ..
    have hu : s.Free u :=
      ⟨fun a ha => ⟨(h.1 a (hs ha)).1, fun hb => (h.1 a (hs ha)).2 (hs hb)⟩,
       fun a b p he ha hb => h.2 a b p he (hs ha) (hs hb)⟩
    have := hu.missing (i := 0) (by decide) (by simp [u])
    exact (Finset.card_erase_add_one hm).symm.le.trans (Nat.add_le_add_right this 1)
  · exact (h.missing (i := 0) (by decide) hm).trans (Nat.le_succ _)

-- Choose offsets 2,4,6 in each nine and 1,3 in each six. The five-position
-- path takes its even or odd positions according to the chosen site.
private def picks (s : Shape) (chosen : Bool) : List ℕ :=
  let path := if chosen then [s.start, s.start + 2, s.start + 4] else [s.start + 1, s.start + 3]
  let nines := (List.range (5 - s.degree)).flatMap fun i =>
    let t := if 9 * i < s.start then 9 * i else 9 * i + 5
    [t + 2, t + 4, t + 6]
  let sixes := (List.range (1 + 3 * ((s.degree + s.carry.toNat) / 2))).flatMap fun i =>
    let t := s.size - 6 * (i + 1)
    [t + 1, t + 3]
  path ++ nines ++ sixes

private def checkPicks (s : Shape) (chosen : Bool) : Bool :=
  let l := s.picks chosen
  decide l.Nodup && l.length == s.score + chosen.toNat &&
    (l.all fun a => 0 < a && a + 1 < s.size && !l.contains (a + 1)) &&
    (s.chords.all fun e => !l.contains e.1 || !l.contains e.2.1) &&
    ((List.range 3).all fun i => l.contains (s.contact i) == chosen)

private theorem picks_valid (s : Shape) (chosen : Bool) : s.checkPicks chosen = true := by
  have h : shapes.all (fun t => t.checkPicks false && t.checkPicks true) = true := by
    decide +kernel
  have hh := List.all_eq_true.mp h s (mem_shapes s)
  simp only [Bool.and_eq_true] at hh
  cases chosen
  · exact hh.1
  · exact hh.2

/-- Both scores can be realized while omitting the two extreme vertices.
The three even positions of the path are chosen together exactly when the
higher score is requested. -/
theorem realize (s : Shape) (chosen : Bool) :
    ∃ t : Finset ℕ, s.Free t ∧ t.card = s.score + chosen.toNat ∧
      (∀ a ∈ t, 0 < a ∧ a + 1 < s.size) ∧
      (∀ i < 3, s.contact i ∈ t ↔ chosen = true) := by
  have ht := s.picks_valid chosen
  simp only [checkPicks, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.not_eq_true', Bool.or_eq_true] at ht
  obtain ⟨⟨⟨⟨hn, hc⟩, hb⟩, he⟩, hp⟩ := ht
  refine ⟨(s.picks chosen).toFinset, ⟨?_, ?_⟩, (List.toFinset_card_of_nodup hn).trans hc, ?_, ?_⟩
  · intro a ha
    obtain ⟨⟨_, hlt⟩, hg⟩ := hb a (List.mem_toFinset.mp ha)
    exact ⟨by omega, by simpa using hg⟩
  · intro a b p h ha hb
    have hne := he _ h
    simp only [List.mem_toFinset] at ha hb
    simp [ha, hb] at hne
  · exact fun a ha => (hb a (List.mem_toFinset.mp ha)).1
  · intro i hi
    rw [List.mem_toFinset, ← List.contains_iff_mem, hp i (List.mem_range.mpr hi)]

end Shape

end MetaMathlibExt.Complexity.NPComplete.CubicTile
