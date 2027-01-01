/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Common

/-!
# Local certificates for Norinori tiles

Number the squares of a 21 by 21 tile in row-major order. A room is listed in an order in
which each square but the last touches a later square, certifying connectivity. A filling is
checked directly. In the other direction we need to reason about *every* filling, including
ones which might try to pair boundary squares with squares across the seam.

The corner certificates concern triples of rooms, one of size three, one of size two and
one for the remaining background. The other rooms come with an elimination order (`seals`)
and paths from the centre to the four ports (`spread`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Norinori.Tile

abbrev Rooms := List (List ℕ)

def adj (x y : ℕ) : Bool :=
  (x / 21 == y / 21 && (x + 1 == y || y + 1 == x)) || x + 21 == y || y + 21 == x

theorem flip {x y : ℕ} (h : adj x y) : adj y x := by
  simp only [adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
  omega

def inside (n : ℕ) : Bool := 21 ≤ n && n < 420 && n % 21 != 0 && n % 21 != 20

def linked : List ℕ → Bool
  | [] => false
  | [_] => true
  | a :: b :: cs => (b :: cs).any (adj a) && linked (b :: cs)

def valid (rooms : Rooms) : Bool :=
  rooms.all linked && rooms.flatten.length == 441 && (List.range 441).all rooms.flatten.contains

def Two {α : Type} (P : α → Prop) : Prop :=
  ∃ a b, a ≠ b ∧ P a ∧ P b ∧ ∀ x, P x → x = a ∨ x = b

theorem Two.cover {P : ℕ → Prop} (h : Two P) {a b : ℕ} (ha : P a) (hb : P b) (hne : a ≠ b)
    (x : ℕ) (hx : P x) : x = a ∨ x = b := by
  obtain ⟨u, v, _, _, _, hc⟩ := h
  have := hc a ha
  have := hc b hb
  have := hc x hx
  grind

structure Local (R : Rooms) (B : ℕ → Prop) : Prop where
  pair : ∀ r ∈ R, Two fun x => x ∈ r ∧ B x
  unique : ∀ {x y z}, B x → B y → B z → adj x y → adj x z → y = z
  near : ∀ x, inside x → B x → ∃ y, y < 441 ∧ B y ∧ adj x y

def Closed (B : ℕ → Prop) (rs : Rooms) : Prop :=
  ∀ x ∈ rs.flatten, B x → ∃ y ∈ rs.flatten, B y ∧ adj x y

def Dominos (B : ℕ → Prop) (rs : Rooms) : Prop :=
  ∀ r ∈ rs, ∃ x ∈ r, ∃ y ∈ r, B x ∧ B y ∧ adj x y

variable {R : Rooms} {B : ℕ → Prop}

theorem Local.forced (h : Local R B) {a b : ℕ} (hp : [a, b] ∈ R) : B a ∧ B b := by
  obtain ⟨x, y, hne, ⟨hx, bx⟩, ⟨hy, by'⟩, _⟩ := h.pair _ hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  grind

-- All neighbours of an endpoint except the (white) middle belong to the background room.
def outlet (a m : ℕ) (bg : List ℕ) : Bool :=
  inside a && (List.range 441).all fun p => !adj a p || p == m || bg.contains p

def corner (a m b u v : ℕ) (bg : List ℕ) : Bool :=
  adj u v && adj u m && v != m && a != b && outlet a m bg && outlet b m bg

def walls : Rooms → Bool
  | [] => true
  | [a, m, b] :: [u, v] :: bg :: rs => corner a m b u v bg && walls rs
  | _ => false

private theorem outlet_partner (h : Local R B) {a m : ℕ} {bg : List ℕ} (ho : outlet a m bg)
    (ba : B a) (wm : ¬B m) : ∃ p ∈ bg, B p ∧ adj a p := by
  rw [outlet, Bool.and_eq_true] at ho
  obtain ⟨hi, hq⟩ := ho
  obtain ⟨p, hp, bp, hap⟩ := h.near a hi ba
  refine ⟨p, ?_, bp, hap⟩
  have hpm : p ≠ m := fun e => wm (e ▸ bp)
  simpa [hap, hpm] using List.all_eq_true.mp hq p (List.mem_range.mpr hp)

-- The two-square room forces the middle of the triple white. Its endpoints must find
-- different partners in the background, accounting for both black squares there.
private theorem corner_closed (h : Local R B) {a m b u v : ℕ} {bg : List ℕ}
    (ok : corner a m b u v bg) (ht : [a, m, b] ∈ R) (hd : [u, v] ∈ R) (hb : bg ∈ R) :
    Closed B [[a, m, b], [u, v], bg] := by
  simp only [corner, Bool.and_eq_true, bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨huv, hum⟩, hvm⟩, hab⟩, ha⟩, hc⟩ := ok
  obtain ⟨bu, bv⟩ := h.forced hd
  have wm : ¬B m := fun bm => hvm (h.unique bu bv bm huv hum)
  have ends : B a ∧ B b := by
    obtain ⟨x, y, ne, ⟨hx, bx⟩, ⟨hy, by'⟩, _⟩ := h.pair _ ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    grind
  obtain ⟨p, hp, bp, hap⟩ := outlet_partner h ha ends.1 wm
  obtain ⟨q, hq, bq, hbq⟩ := outlet_partner h hc ends.2 wm
  have hn : p ≠ q := by
    rintro rfl
    exact hab (h.unique bp ends.1 ends.2 (flip hap) (flip hbq))
  intro x hx bx
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append,
    List.nil_append, List.mem_cons] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl | hx
  · exact ⟨p, by simp [hp], bp, hap⟩
  · exact (wm bx).elim
  · exact ⟨q, by simp [hq], bq, hbq⟩
  · exact ⟨v, by simp, bv, huv⟩
  · exact ⟨u, by simp, bu, flip huv⟩
  · rcases (h.pair _ hb).cover ⟨hp, bp⟩ ⟨hq, bq⟩ hn x ⟨hx, bx⟩ with rfl | rfl
    · exact ⟨a, by simp, ends.1, flip hap⟩
    · exact ⟨b, by simp, ends.2, flip hbq⟩

private theorem walls_closed (h : Local R B) {rs : Rooms} (sub : rs ⊆ R) (hw : walls rs) :
    Closed B rs := by
  induction rs using walls.induct with
  | case1 => simp [Closed]
  | case2 a m b u v bg rs ih =>
    rw [walls, Bool.and_eq_true] at hw
    have h₁ := corner_closed h hw.1 (sub (by simp)) (sub (by simp)) (sub (by simp))
    have h₂ := ih (fun _ hx => sub (by simp [hx])) hw.2
    change Closed B ([[a, m, b], [u, v], bg] ++ rs)
    intro x hx bx
    rw [List.flatten_append, List.mem_append] at hx
    rw [List.flatten_append]
    rcases hx with hx | hx
    · obtain ⟨y, hy, by', he⟩ := h₁ x hx bx
      exact ⟨y, List.mem_append_left _ hy, by', he⟩
    · obtain ⟨y, hy, by', he⟩ := h₂ x hx bx
      exact ⟨y, List.mem_append_right _ hy, by', he⟩
  | case3 => simp_all [walls]

def safe (x : ℕ) (rs : Rooms) : Bool := inside x && !(rs.any fun r => r.any (adj x))

def seals : Rooms → Bool
  | [] => true
  | r :: rs => (r.all fun x => r.all fun y => x == y || adj x y || safe x rs || safe y rs) &&
      seals rs

private def Near (B : ℕ → Prop) (rs : Rooms) : Prop :=
  ∀ x ∈ rs.flatten, inside x → B x → ∃ y ∈ rs.flatten, B y ∧ adj x y

private theorem safe_pair {r : List ℕ} {rs : Rooms} (hn : Near B (r :: rs))
    {x y : ℕ} (hx : x ∈ r) (bx : B x) (hs : safe x rs)
    (hc : ∀ z, z ∈ r ∧ B z → z = x ∨ z = y) : adj x y := by
  rw [safe, Bool.and_eq_true, Bool.not_eq_true'] at hs
  obtain ⟨hi, hs⟩ := hs
  obtain ⟨z, hz, bz, hxz⟩ := hn x (by simp [hx]) hi bx
  rw [List.flatten_cons, List.mem_append] at hz
  rcases hz with hz | hz
  · rcases hc z ⟨hz, bz⟩ with rfl | rfl
    · simp [adj] at hxz
    · exact hxz
  · obtain ⟨s, hs', hz⟩ := List.mem_flatten.mp hz
    have h' : (rs.any fun r => r.any (adj x)) = true :=
      List.any_eq_true.mpr ⟨s, hs', List.any_eq_true.mpr ⟨z, hz, hxz⟩⟩
    simp [hs] at h'

-- No two nonadjacent squares in the next room can both find partners outside it.
-- Once the domino is established, neither of its cells can serve a later room.
private theorem sealed_dominos (h : Local R B) {rs : Rooms} (sub : rs ⊆ R)
    (hn : Near B rs) (hs : seals rs) (nd : rs.flatten.Nodup) : Dominos B rs := by
  induction rs with
  | nil => simp [Dominos]
  | cons r rs ih =>
    rw [List.flatten_cons, List.nodup_append] at nd
    rw [seals, Bool.and_eq_true] at hs
    obtain ⟨x, y, hne, ⟨hx, bx⟩, ⟨hy, by'⟩, hc⟩ := h.pair r (sub (by simp))
    have hxy : adj x y := by
      have ht := List.all_eq_true.mp (List.all_eq_true.mp hs.1 x hx) y hy
      simp only [Bool.or_eq_true, beq_iff_eq] at ht
      rcases ht with ((e | e) | e) | e
      · contradiction
      · exact e
      · exact safe_pair hn hx bx e hc
      · exact flip (safe_pair hn hy by' e (fun z hz => (hc z hz).symm))
    have hnext : Near B rs := by
      intro z hz hz' bz
      obtain ⟨w, hw, bw, he⟩ := hn z (by simp [hz]) hz' bz
      rw [List.flatten_cons, List.mem_append] at hw
      rcases hw with hw | hw
      · rcases hc w ⟨hw, bw⟩ with rfl | rfl
        · exact (nd.2.2 _ hy _ hz (h.unique bx by' bz hxy (flip he))).elim
        · exact (nd.2.2 _ hx _ hz (h.unique by' bx bz (flip hxy) (flip he))).elim
      · exact ⟨w, hw, bw, he⟩
    intro s hs'
    rcases List.mem_cons.mp hs' with rfl | hsr
    · exact ⟨x, hx, y, hy, bx, by', hxy⟩
    · exact ih (fun _ hm => sub (List.mem_cons_of_mem _ hm)) hnext hs.2 nd.2.1 s hsr

theorem valid_spec (ok : valid R) : (∀ x, x ∈ R.flatten ↔ x < 441) ∧ R.flatten.Nodup := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    List.contains_iff_mem] at ok
  have sub : Finset.range 441 ⊆ R.flatten.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (ok.2 x (Finset.mem_range.mp hx))
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_range, ← ok.1.2]; exact List.toFinset_card_le R.flatten)
  have hcard := congrArg Finset.card eq
  rw [Finset.card_range] at hcard
  refine ⟨fun x => ?_, (Multiset.toFinset_card_eq_card_iff_nodup (m := ⟦R.flatten⟧)).mp
    (hcard.symm.trans ok.1.2.symm)⟩
  rw [← List.mem_toFinset, ← eq, Finset.mem_range]

theorem active_dominos {rs ws : Rooms} (h : Local (rs ++ ws) B) (ok : valid (rs ++ ws))
    (hw : walls ws) (hs : seals rs) : Dominos B rs := by
  obtain ⟨hm, nd⟩ := valid_spec ok
  rw [List.flatten_append, List.nodup_append] at nd
  have hcl := walls_closed h (fun _ hx => List.mem_append_right rs hx) hw
  refine sealed_dominos h (fun _ hx => List.mem_append_left ws hx) ?_ hs nd.1
  intro x hx hi bx
  obtain ⟨y, hy, by', hxy⟩ := h.near x hi bx
  have hym := (hm _).mpr hy
  rw [List.flatten_append, List.mem_append] at hym
  rcases hym with hym | hym
  · exact ⟨y, hym, by', hxy⟩
  · obtain ⟨z, hz, bz, hyz⟩ := hcl y hym by'
    exact (nd.2.2 _ hx _ hz (h.unique by' bx bz (flip hxy) hyz)).elim

-- Each step lists one room and its input and output. A black square in the preceding
-- room blocks the input. Every possible domino uses either the input or the output.
abbrev Step := List ℕ × ℕ × ℕ

def pathCheck (rs : Rooms) : List ℕ → ℕ → List Step → ℕ → Bool
  | _, p, [], q => p == q
  | prev, p, (r, i, o) :: tail, q =>
      rs.contains r && !prev.contains i && adj p i &&
        (r.all fun x => r.all fun y => !adj x y || x == i || y == i || x == o || y == o) &&
        pathCheck rs r o tail q

def Occupied (B : ℕ → Prop) (p : ℕ) : Prop := B p ∧ ∃ t, B t ∧ adj p t

private theorem path_sound {rs : Rooms} (h : Local R B) (hd : Dominos B rs)
    {p q : ℕ} {r : List ℕ} {steps : List Step}
    (hp : pathCheck rs r p steps q) (bp : B p) (partner : ∃ t ∈ r, B t ∧ adj p t) :
    Occupied B q := by
  induction steps generalizing p r with
  | nil =>
    simp only [pathCheck, beq_iff_eq] at hp
    obtain ⟨t, _, bt, ht⟩ := partner
    exact hp ▸ (show Occupied B p from ⟨bp, t, bt, ht⟩)
  | cons st tail ih =>
    obtain ⟨s, i, o⟩ := st
    simp only [pathCheck, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      List.contains_iff_mem] at hp
    obtain ⟨⟨⟨⟨hs, hi⟩, hpi⟩, hall⟩, hn⟩ := hp
    obtain ⟨t, ht, bt, hpt⟩ := partner
    have wi : ¬B i := fun bi => hi (h.unique bp bt bi hpt hpi ▸ ht)
    obtain ⟨x, hx, y, hy, bx, by', hxy⟩ := hd s hs
    have htest := List.all_eq_true.mp (List.all_eq_true.mp hall x hx) y hy
    simp only [hxy, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at htest
    rcases htest with ((rfl | rfl) | rfl) | rfl
    · contradiction
    · contradiction
    · exact ih hn bx ⟨y, hy, by', hxy⟩
    · exact ih hn by' ⟨x, hx, bx, flip hxy⟩

-- A certificate supplies one path to each of the four ports, in north, east, south,
-- west order. The disjunctions describe what a domino at the centre forces.
structure Paths where
  north : List Step
  east : List Step
  south : List Step
  west : List Step

def Gates (P : ℕ → Prop) (s : Option Bool) : Prop :=
  (P 10 ∨ P 430) ∧ (P 210 ∨ P 230 ∨ (s = some true ∧ P 430) ∨ (s = some false ∧ P 10))

def spread (rs : Rooms) (s : Option Bool) (r : List ℕ) (t : Paths) : Bool :=
  let hit (x y : ℕ) (path : List Step) (q : ℕ) :=
    pathCheck rs r x path q || pathCheck rs r y path q
  rs.contains r && r.all fun x => r.all fun y => !adj x y ||
    ((hit x y t.north 10 || hit x y t.south 430) &&
      (hit x y t.west 210 || hit x y t.east 230 ||
       (s == some true && hit x y t.south 430) || (s == some false && hit x y t.north 10)))

theorem gate_sound {rs ws : Rooms} (h : Local (rs ++ ws) B) (ok : valid (rs ++ ws))
    (hw : walls ws) (hs : seals rs) {s : Option Bool} {r : List ℕ} {t : Paths}
    (cert : spread rs s r t) : Gates (Occupied B) s := by
  have hd := active_dominos h ok hw hs
  simp only [spread, Bool.and_eq_true, List.contains_iff_mem] at cert
  obtain ⟨x, hx, y, hy, bx, by', hxy⟩ := hd _ cert.1
  have test := List.all_eq_true.mp (List.all_eq_true.mp cert.2 x hx) y hy
  simp only [hxy, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at test
  have force {p : List Step} {q : ℕ} (he : pathCheck rs r x p q ∨ pathCheck rs r y p q) :
      Occupied B q := by
    rcases he with he | he
    · exact path_sound h hd he bx ⟨y, hy, by', hxy⟩
    · exact path_sound h hd he by' ⟨x, hx, bx, flip hxy⟩
  refine ⟨test.1.imp force force, ?_⟩
  rcases test.2 with ((hh | hh) | ⟨e, hh⟩) | ⟨e, hh⟩
  · exact .inl (force hh)
  · exact .inr (.inl (force hh))
  · exact .inr (.inr (.inl ⟨e, force hh⟩))
  · exact .inr (.inr (.inr ⟨e, force hh⟩))

-- For the forward direction, all partners are internal. The list of black squares and
-- its four boundary bits are checked together, so that only seams remain to verify.
structure Ports where
  north : Bool
  east : Bool
  south : Bool
  west : Bool

def boundary (p : Ports) (x : ℕ) : Bool :=
  (x == 10 && p.north) || (x == 230 && p.east) ||
  (x == 430 && p.south) || (x == 210 && p.west)

structure Filling (R : Rooms) (p : Ports) (B : ℕ → Prop) : Prop where
  pair : ∀ r ∈ R, Two fun x => x ∈ r ∧ B x
  mate : ∀ x, B x → ∃! y, B y ∧ adj x y
  edge : ∀ x, B x → inside x ∨ boundary p x
  bound : ∀ x, B x → x < 441

def check (rooms : Rooms) (p : Ports) (black : List ℕ) : Bool :=
  (rooms.all fun r => (r.filter black.contains).length == 2) &&
    black.all fun x => (black.filter (adj x)).length == 1 &&
      (inside x || boundary p x) && x < 441

theorem check_sound (ok : valid R) {p : Ports} {black : List ℕ} (hc : check R p black) :
    ∃ B, Filling R p B := by
  simp only [check, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hc
  refine ⟨fun x => x ∈ black, ?_, ?_, fun x hx => (hc.2 _ hx).1.2,
    fun x hx => (hc.2 _ hx).2⟩
  · intro r hr
    obtain ⟨a, b, he⟩ := List.length_eq_two.mp (hc.1 r hr)
    have nd := ((List.nodup_flatten.mp (valid_spec ok).2).1 r hr).filter black.contains
    rw [he] at nd
    have hmem (x) : x ∈ r ∧ x ∈ black ↔ x = a ∨ x = b := by
      simpa using (show x ∈ r.filter black.contains ↔ x ∈ [a,b] by rw [he])
    exact ⟨a, b, by simpa using nd, (hmem a).mpr (.inl rfl), (hmem b).mpr (.inr rfl),
      fun x => (hmem x).mp⟩
  · intro x hx
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (hc.2 x hx).1.1
    have hmem (y) : y ∈ black ∧ adj x y ↔ y = a := by
      simpa using (show y ∈ black.filter (adj x) ↔ y ∈ [a] by rw [ha])
    exact ⟨a, (hmem a).mpr rfl, fun y => (hmem y).mp⟩

end MetaMathlibExt.Complexity.NPComplete.Norinori.Tile
