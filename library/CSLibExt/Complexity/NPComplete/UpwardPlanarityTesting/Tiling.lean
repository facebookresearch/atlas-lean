/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Patches
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Abel

/-!
# Triangulating a prescribed sequence of angles

A switch reverses the direction along the boundary, while a mixed corner continues it.
A large switch followed by a small one, with any number of mixed vertices in between,
can be cut off by a fan. Its center becomes a mixed vertex of the remaining polygon.
Once only the two small switches remain, cone both chains to a common point.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Patch

/-- The number of marks at the corner is zero, one or two respectively. -/
inductive Angle where
  | small | mixed | large

open Angle

/-- A list of corners, in boundary order. -/
abbrev Outline := List (Site × Angle)

/-- Start of a path, defaulting to its endpoint for an empty path. -/
def start : Outline → Site → Site
  | [], y => y
  | (x, _) :: _, _ => x

/-- The direction after traversing a corner with incoming direction `b`. -/
def turn : Angle → Bool → Bool
  | mixed, b => b
  | small, b => !b
  | large, b => !b

/-- Direction on reaching the endpoint. -/
def finish : Outline → Bool → Bool
  | [], b => b
  | (_, a) :: l, b => finish l (turn a b)

/-- Number of small switches minus number of large ones. -/
def excess : Outline → ℤ
  | [] => 0
  | (_, small) :: l => 1 + excess l
  | (_, mixed) :: l => excess l
  | (_, large) :: l => -1 + excess l

/-- The marks at one corner. -/
def units (x : Site) : Angle → Record
  | small => 0
  | mixed => mark x
  | large => mark x + mark x

/-- The boundary darts and marks along a path, not including a mark at the endpoint. -/
def trace : Outline → Bool → Site → Record
  | [], _, _ => 0
  | (x, a) :: l, b, y => units x a + side x (start l y) (turn a b) + trace l (turn a b) y

variable {l m : Outline} {b : Bool} {x y : Site}

/-- Starting vertex of two successive paths when the first has a fixed starting point. -/
theorem start_append (l m : Outline) (x : Site) :
    start (l ++ m) x = start l (start m x) := by cases l <;> rfl

/-- Successive paths compose their changes of direction. -/
theorem finish_append (l m : Outline) (b : Bool) :
    finish (l ++ m) b = finish m (finish l b) := by
  induction l generalizing b with
  | nil => rfl
  | cons t l ih => simp [finish, ih]

/-- The switch excess is additive under concatenation. -/
theorem excess_append (l m : Outline) : excess (l ++ m) = excess l + excess m := by
  induction l with
  | nil => simp [excess]
  | cons t l ih => obtain ⟨x, a⟩ := t; cases a <;> simp [excess, ih, add_assoc]

/-- Concatenation records each dart and each nonterminal corner once. -/
theorem trace_append (l m : Outline) (b : Bool) (x : Site) :
    trace (l ++ m) b x = trace l b (start m x) + trace m (finish l b) x := by
  induction l generalizing b with
  | nil => simp [trace, finish]
  | cons t l ih => simp [trace, finish, ih, start_append, add_assoc]

private theorem incident (h : x ∈ l.map Prod.fst) (b : Bool) (y : Site) :
    ∃ v d, (x, v, d) ∈ (trace l b y).1 := by
  induction l generalizing b with
  | nil => simp at h
  | cons t l ih =>
    obtain ⟨u, a⟩ := t
    rcases List.mem_cons.mp h with rfl | g
    · exact ⟨_, _, Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
        (.inr (Multiset.mem_singleton_self _))))⟩
    · obtain ⟨v, d, m⟩ := ih g (turn a b)
      exact ⟨v, d, Multiset.mem_add.mpr (.inr m)⟩

private def straight (l : List Site) : Outline := l.map (·, mixed)

private def rays (b : Bool) (l : List Site) := l.map (·, b)

private def road (b : Bool) (x : Site) (l : List Site) (y : Site) :=
  side x (start (straight l) y) b + trace (straight l) b y

private theorem road_nil (b : Bool) (x y : Site) : road b x [] y = side x y b := by
  simp [road, straight, start, trace]

private theorem road_cons (b : Bool) (x u : Site) (l : List Site) (y : Site) :
    road b x (u :: l) y = side x u b + mark u + road b u l y := by
  simp [road, straight, trace, units, turn, start, add_assoc]

private theorem spokes_cons (z : Site) (b : Bool) (u : Site) (l : List Site) :
    spokes z (rays b (u :: l)) = pair z u b + spokes z (rays b l) := by
  simp [spokes, rays]

private theorem fan (b : Bool) (z x : Site) (l : List Site) (y : Site) :
    Tiled (side z x b + road b x l y + side y z (!b) + mark x + spokes z (rays b l)) := by
  induction l generalizing x with
  | nil => simpa [spokes, rays, road_nil] using Tiled.tri z x y b
  | cons u l ih =>
    have h := (Tiled.tri z x u b).add (ih u) (x := u) (y := z) (b := !b)
      (by simp [side]) (by simp [side])
    rw [road_cons, spokes_cons, pair]
    convert h using 1
    abel

private theorem first_half (b : Bool) (z x : Site) (l : List Site) (y : Site) :
    Tiled (road b x l y + side y z (!b) + side z x (!b) + mark z + spokes z (rays b l)) := by
  cases l with
  | nil =>
    simp only [road_nil, rays, spokes, List.map_nil, List.sum_nil, add_zero]
    convert Tiled.tri y z x (!b) using 1
    rw [Bool.not_not]; abel
  | cons u l =>
    have h := (Tiled.tri u z x (!b)).add (fan b z u l y) (x := u) (y := z) (b := !b)
      (by simp [side]) (by simp [side])
    rw [road_cons, spokes_cons, pair]
    simp only [Bool.not_not] at h
    convert h using 1
    abel

private theorem last_half (b : Bool) (z x : Site) (l : List Site) (y : Site) :
    Tiled (road (!b) x l y + side y z b + side z x b + mark z + spokes z (rays b l)) := by
  induction l generalizing x with
  | nil =>
    simp only [road_nil, rays, spokes, List.map_nil, List.sum_nil, add_zero]
    convert Tiled.tri y z x b using 1
    abel
  | cons u l ih =>
    have h := (Tiled.tri x u z (!b)).add (ih u) (x := u) (y := z) (b := !b)
      (by simp [side]) (by simp [side])
    rw [road_cons, spokes_cons, pair]
    simp only [Bool.not_not] at h
    convert h using 1
    abel

private theorem simple_straight (l : List Site) : (straight l).map Prod.fst = l := by
  simp [straight, Function.comp_def]

private theorem finish_straight (l : List Site) (b : Bool) : finish (straight l) b = b := by
  induction l <;> simp_all [straight, finish, turn]

private theorem excess_straight (l : List Site) : excess (straight l) = 0 := by
  induction l <;> simp_all [straight, excess]

private theorem through (x : Site) (a : Angle) (l : List Site) (m : Outline) (b : Bool)
    (y : Site) : trace ((x, a) :: (straight l ++ m)) b y =
      units x a + road (turn a b) x l (start m y) + trace m (turn a b) y := by
  rw [trace, trace_append, start_append, finish_straight, road]
  abel

private theorem bipolar (x y : Site) (l m : List Site) (b : Bool)
    (nd : (x :: (l ++ y :: m)).Nodup) :
    Tiled (trace ((x, small) :: (straight l ++ (y, small) :: (straight m ++ []))) (!b) x) := by
  let r := (x, !b) :: (rays b l ++ (y, b) :: rays b m)
  have eq : r.map Prod.fst = x :: (l ++ y :: m) := by simp [r, rays, Function.comp_def]
  refine Tiled.hide r (eq.symm ▸ nd) (fun u hu => incident ?_ _ _) ?_
  · simpa only [List.map_cons, List.map_append, List.map_nil, simple_straight, List.append_nil]
      using (eq ▸ hu : u ∈ x :: (l ++ y :: m))
  intro s
  obtain ⟨z, nz⟩ := Infinite.exists_notMem_finset s
  refine ⟨z, nz, ?_⟩
  have tile := (first_half b z x l y).add (last_half b z y m x) (x := y) (y := z) (b := !b)
    (by simp [side]) (by simp [side])
  rw [through, through]
  simp only [r, start, units, turn, Bool.not_not, trace, spokes, List.map_cons, List.map_append,
    List.sum_cons, List.sum_append, pair] at tile ⊢
  convert tile using 1
  abel

private def big : Outline → ℕ
  | [] => 0
  | (_, large) :: l => big l + 1
  | (_, small) :: l => big l
  | (_, mixed) :: l => big l

private theorem big_append (l m : Outline) : big (l ++ m) = big l + big m := by
  induction l with
  | nil => simp [big]
  | cons t l ih => obtain ⟨x, a⟩ := t; cases a <;> simp [big, ih]; omega

private theorem big_straight (l : List Site) : big (straight l) = 0 := by
  induction l <;> simp_all [straight, big]

private theorem split_first (l : Outline) : (∃ u, l = straight u) ∨
    (∃ u x t, l = straight u ++ (x, small) :: t) ∨
    ∃ u x t, l = straight u ++ (x, large) :: t := by
  induction l with
  | nil => exact .inl ⟨[], rfl⟩
  | cons t l ih =>
    obtain ⟨x, a⟩ := t
    cases a with
    | small => exact .inr (.inl ⟨[], x, l, rfl⟩)
    | large => exact .inr (.inr ⟨[], x, l, rfl⟩)
    | mixed =>
      rcases ih with ⟨u, rfl⟩ | ⟨u, y, t, rfl⟩ | ⟨u, y, t, rfl⟩
      · exact .inl ⟨x :: u, rfl⟩
      · exact .inr (.inl ⟨x :: u, y, t, rfl⟩)
      · exact .inr (.inr ⟨x :: u, y, t, rfl⟩)

private theorem consecutive (x : Site) (l : Outline) (h : 0 < excess l) :
    ∃ p a u v q, (x, large) :: l = p ++ (a, large) :: (straight u ++ (v, small) :: q) := by
  rcases split_first l with ⟨u, rfl⟩ | ⟨u, y, t, rfl⟩ | ⟨u, y, t, rfl⟩
  · rw [excess_straight] at h; omega
  · exact ⟨[], x, u, y, t, rfl⟩
  · rw [excess_append, excess_straight, excess] at h
    obtain ⟨p, a, s, v, q, e⟩ := consecutive y t (by omega)
    refine ⟨(x, large) :: (straight u ++ p), a, s, v, q, ?_⟩
    rw [List.cons_append, List.append_assoc, ← e]
termination_by l.length
decreasing_by subst_vars; simp; omega

private def loop (l : Outline) (b : Bool) := trace l b (start l default)

private structure Polygon (l : Outline) (b : Bool) (n : ℕ) : Prop where
  simple : (l.map Prod.fst).Nodup
  close : finish l b = b
  balance : excess l = 2
  bound : big l ≤ n

private theorem Polygon.roll {n : ℕ} (h : Polygon (l ++ m) b n) :
    Polygon (m ++ l) (finish l b) n ∧ loop (l ++ m) b = loop (m ++ l) (finish l b) := by
  obtain ⟨nd, hd, eq, le⟩ := h
  rw [List.map_append] at nd
  rw [finish_append] at hd
  rw [excess_append] at eq
  rw [big_append] at le
  refine ⟨⟨by rw [List.map_append, List.nodup_append_comm]; exact nd,
    by rw [finish_append, hd], by rw [excess_append, add_comm, eq],
    by rw [big_append, add_comm]; exact le⟩, ?_⟩
  unfold loop
  rw [trace_append, trace_append m l, hd, add_comm]
  cases l <;> cases m <;> simp [trace, start]

private theorem trim {n : ℕ} {u : List Site}
    (h : Polygon ((x, large) :: (straight u ++ (y, small) :: m)) b (n + 1))
    (ih : ∀ l b, Polygon l b n → Tiled (loop l b)) :
    Tiled (loop ((x, large) :: (straight u ++ (y, small) :: m)) b) := by
  obtain ⟨nd, hd, eq, le⟩ := h
  rw [finish, finish_append, finish_straight, finish, turn, turn, Bool.not_not] at hd
  rw [excess, excess_append, excess_straight, excess] at eq
  rw [big, big_append, big_straight, big] at le
  simp only [List.map_cons, List.map_append, simple_straight] at nd
  have ds := List.nodup_cons.mp nd
  obtain ⟨ul, ym, sep⟩ := List.nodup_append.mp ds.2
  have dc := List.nodup_cons.mp ym
  have no := ds.1
  simp only [List.mem_append, List.mem_cons, not_or] at no
  have nm : m ≠ [] := by rintro rfl; rw [excess] at eq; omega
  obtain ⟨⟨c, a⟩, t, rfl⟩ := List.exists_cons_of_ne_nil nm
  let r := (x, !b) :: (rays (!b) u ++ [(y, !b), (c, b)])
  have er : r.map Prod.fst = x :: (u ++ [y, c]) := by simp [r, rays, Function.comp_def]
  have nr : (r.map Prod.fst).Nodup := by
    rw [er]
    refine nd.sublist ?_
    exact List.Sublist.cons_cons _ (List.Sublist.append (List.Sublist.refl _)
      (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))))
  refine Tiled.hide r nr (fun v hv => incident ?_ _ _) ?_
  · rw [er] at hv
    simp only [List.map_cons, List.map_append, simple_straight, List.mem_append, List.mem_cons,
      List.not_mem_nil] at hv ⊢
    grind only
  intro s
  obtain ⟨z, nz⟩ := Infinite.exists_notMem_finset
    (insert x (s ∪ (((c, a) :: t).map Prod.fst).toFinset))
  simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset, not_or] at nz
  refine ⟨z, nz.2.1, ?_⟩
  have smallTile := ih ((x, mixed) :: (z, mixed) :: (c, a) :: t) b
    ⟨List.nodup_cons.mpr ⟨by rw [List.map_cons, List.mem_cons, not_or]
                             exact ⟨Ne.symm nz.1, no.2.2⟩,
      List.nodup_cons.mpr ⟨nz.2.2, dc.2⟩⟩, hd, by rw [excess, excess]; omega,
      by rw [big, big]; omega⟩
  have ear := (fan (!b) z x u y).add (Tiled.tri c z y (!b)) (x := y) (y := z) (b := b)
    (by simp [side]) (by simp [side])
  have all := smallTile.add ear (x := x) (y := z) (b := b)
    (by simp [loop, trace, start, side, turn]) (by simp [side])
  unfold loop at all ⊢
  rw [through]
  simp only [trace, start, turn, units, Bool.not_not, r, spokes, List.map_cons, List.map_append,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, pair] at all ⊢
  convert all using 1
  abel

private theorem lower (l : Outline) : -(big l : ℤ) ≤ excess l := by
  induction l with
  | nil => simp [big, excess]
  | cons t l ih => obtain ⟨x, a⟩ := t; cases a <;> simp [big, excess] <;> omega

private theorem two_switches {n : ℕ} (h : Polygon l b n) (e : big l = 0) : Tiled (loop l b) := by
  have bal := h.balance
  rcases split_first l with ⟨u, rfl⟩ | ⟨u, x, t, rfl⟩ | ⟨u, x, t, rfl⟩
  · rw [excess_straight] at bal; omega
  · obtain ⟨g, eq⟩ := h.roll
    rw [eq, List.cons_append]
    rw [List.cons_append] at g
    have ev : big (t ++ straight u) = 0 := by
      rw [big_append, big_straight, big] at e
      rw [big_append, big_straight]; omega
    generalize t ++ straight u = v at g ev ⊢
    have bv := g.balance
    rcases split_first v with ⟨w, rfl⟩ | ⟨w, y, s, rfl⟩ | ⟨w, y, s, rfl⟩
    · rw [excess, excess_straight] at bv; omega
    · rw [big_append, big_straight, big] at ev
      rw [excess, excess_append, excess_straight, excess] at bv
      rcases split_first s with ⟨a, rfl⟩ | ⟨a, z, r, rfl⟩ | ⟨a, z, r, rfl⟩
      · have nd := g.simple
        simp only [List.map_cons, List.map_append, simple_straight] at nd
        simpa only [List.append_nil, Bool.not_not, loop, start]
          using bipolar x y w a (!(finish (straight u) b)) nd
      · rw [excess_append, excess_straight, excess] at bv
        rw [big_append, big_straight, big] at ev
        have := lower r
        omega
      · rw [big_append, big_straight, big] at ev; omega
    · rw [big_append, big_straight, big] at ev; omega
  · rw [big_append, big_straight, big] at e; omega

private theorem pick (l : Outline) (h : big l ≠ 0) : ∃ u x t, l = u ++ (x, large) :: t := by
  induction l with
  | nil => exact (h rfl).elim
  | cons t l ih =>
    obtain ⟨x, a⟩ := t
    cases a with
    | large => exact ⟨[], x, l, rfl⟩
    | small | mixed =>
      obtain ⟨u, y, s, rfl⟩ := ih h
      exact ⟨_ :: u, y, s, rfl⟩

private theorem fill (n : ℕ) (l : Outline) (b : Bool) (h : Polygon l b n) : Tiled (loop l b) := by
  induction n generalizing l b with
  | zero => exact two_switches h (Nat.eq_zero_of_le_zero h.bound)
  | succ n ih =>
    by_cases e : big l = 0
    · exact two_switches h e
    obtain ⟨u, x, t, rfl⟩ := pick l e
    obtain ⟨g, eq⟩ := h.roll
    rw [eq, List.cons_append]
    rw [List.cons_append] at g
    have a := g.balance
    rw [excess] at a
    obtain ⟨p, v, w, y, q, f⟩ := consecutive x (t ++ u) (by omega)
    rw [f] at g ⊢
    obtain ⟨j, k⟩ := g.roll
    rw [k, List.cons_append, List.append_assoc, List.cons_append]
    rw [List.cons_append, List.append_assoc, List.cons_append] at j
    exact trim j ih

/-- For a list of distinct sites whose final direction equals the initial one and whose
small switches outnumber the large ones by two, the closed trace satisfies `Tiled`. -/
theorem tile (nd : (l.map Prod.fst).Nodup) (cl : finish l b = b) (sum : excess l = 2) :
    Tiled (trace l b (start l default)) := fill (big l) l b ⟨nd, cl, sum, le_rfl⟩

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Patch
