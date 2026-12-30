/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OneByNEdgeMatchingPuzzleDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SAT reduces to 1 × n EDGE-MATCHING PUZZLE

This module proves `satDec_polyManyOneRed_oneByNEdgeMatchingPuzzle`: SAT reduces to 1 × n
EDGE-MATCHING PUZZLE.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.OneByNEdgeMatchingPuzzle

open MetaMathlibExt.ComplexityTheory BitstringEncoding Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding
open EdgeMatchingPuzzle (rotate EdgeMatchingPuzzleFeasible)

/-! ### The tiles of a formula

In a strip, a tile shows its neighbors either its left and right sides or its bottom and top sides.
A tile is written here as a link: a pair of joints `(left, bottom)` and `(right, top)`, of which it
shows either both first colors (the side `true`) or both second colors (the side `false`). -/

private abbrev Joint := ℕ × ℕ

private abbrev Link := Joint × Joint

-- The tile `(top, right, bottom, left)` of a link.
private def tile (e : Link) : ℕ × ℕ × ℕ × ℕ := (e.2.2, e.2.1, e.1.2, e.1.1)

-- The colors: `0`, `1` and `2`, an odd color for each clause and an even color for each stop of
-- the route below.
private def clauseColor (j : ℕ) : ℕ := 2 * j + 3

private def ownColor (i : ℕ) : ℕ := 2 * i + 4

-- The literal occurrences of a formula: the clause number, the variable and the polarity.
private def occ (φ : CNF) : List (ℕ × ℕ × Bool) :=
  φ.zipIdx.flatMap fun q => q.1.map fun l => (q.2, l)

-- The variables that occur in a formula, each once.
private def vars (φ : CNF) : List ℕ := ((occ φ).map fun o => o.2.1).reverse.dedup

-- A stop of the route: whether it is a hub, and otherwise a clause number and a polarity.
private abbrev Stop := Bool × ℕ × Bool

-- The stops at the occurrences of the variable `v`, without and with a hub after them.
private def visits (φ : CNF) (v : ℕ) : List Stop :=
  (occ φ).flatMap fun o => if decide (o.2.1 = v) then [(false, o.1, o.2.2)] else []

private def stops (φ : CNF) (v : ℕ) : List Stop := visits φ v ++ [(true, 0, true)]

-- The route runs through the occurrences of one variable after another.
private def route (φ : CNF) : List Stop := (vars φ).flatMap (stops φ)

-- The joint at the stop `q.1`, which has number `q.2` on the route. At an occurrence, the color of
-- the clause is the first color for a positive literal and the second color for a negative one; the
-- other color is the stop's own.
private def joint (q : Stop × ℕ) : Joint :=
  if q.1.1 then (0, 0) else
    if q.1.2.2 then (clauseColor q.1.2.1, ownColor q.2) else (ownColor q.2, clauseColor q.1.2.1)

private def joints (φ : CNF) : List Joint := (route φ).zipIdx.map joint

-- The tile whose four sides have the color of clause `j`.
private def loop (j : ℕ) : Link :=
  ((clauseColor j, clauseColor j), (clauseColor j, clauseColor j))

-- One link between any two consecutive joints of the route, started at a hub; one for each clause;
-- and one for each of the two ends of the strip.
private def links (φ : CNF) : List Link :=
  ((0, 0) :: joints φ).zip (joints φ) ++
    ((List.range φ.length).map loop ++ [((1, 1), (0, 0)), ((0, 0), (2, 2))])

private def puzzle (φ : CNF) : OneByNEdgeMatchingPuzzleInstance := (links φ).map tile

/-! ### Strips as trails -/

-- The puzzle on a strip, with its cells numbered from left to right.
private theorem feasible_strip_iff (T : List (ℕ × ℕ × ℕ × ℕ)) :
    EdgeMatchingPuzzleFeasible (strip T) ↔ ∃ f : Fin T.length → Fin T.length,
      Function.Bijective f ∧ ∃ k : Fin T.length → Fin 4, ∀ x x' : Fin T.length,
        (x' : ℕ) = (x : ℕ) + 1 → (rotate^[k x] T[f x]).2.1 = (rotate^[k x'] T[f x']).2.2.2 := by
  constructor
  · rintro ⟨place, hbij, turns, hh, -⟩
    let y : Fin (strip T).2.1 := (0 : Fin 1)
    refine ⟨fun x => place (y, x), ⟨fun a b h => congrArg Prod.snd (hbij.1 h), fun i => ?_⟩,
      fun x => turns (y, x), fun x x' => hh y x x'⟩
    obtain ⟨⟨y', x⟩, hx⟩ := hbij.2 i
    obtain rfl : y = y' := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨x, hx⟩
  · rintro ⟨f, hf, k, h⟩
    refine ⟨fun q => f q.2, ⟨fun a b hab => Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
      (hf.1 hab), fun i => ?_⟩, fun q => k q.2, fun _ => h, ?_⟩
    · obtain ⟨x, hx⟩ := hf.2 i
      exact ⟨((0 : Fin 1), x), hx⟩
    · rintro ⟨y, hy⟩ ⟨y', hy'⟩ x hyy
      simp only [strip] at hy hy' hyy
      omega

-- The color of a joint on the side `b`.
private def pick (b : Bool) (p : Joint) : ℕ := if b then p.1 else p.2

-- A link that shows the side `b` shows the color `c` at one of its two ends.
private def Shows (b : Bool) (e : Link) (c : ℕ) : Prop := pick b e.1 = c ∨ pick b e.2 = c

-- However it is turned, a tile shows one of its two sides, in one of the two directions.
private theorem turned (k : Fin 4) (e : Link) : ∃ b : Bool,
    ((rotate^[k] (tile e)).2.2.2 = pick b e.1 ∧ (rotate^[k] (tile e)).2.1 = pick b e.2) ∨
      ((rotate^[k] (tile e)).2.2.2 = pick b e.2 ∧ (rotate^[k] (tile e)).2.1 = pick b e.1) := by
  match k with
  | 0 => exact ⟨true, .inl ⟨rfl, rfl⟩⟩
  | 1 => exact ⟨false, .inl ⟨rfl, rfl⟩⟩
  | 2 => exact ⟨true, .inr ⟨rfl, rfl⟩⟩
  | 3 => exact ⟨false, .inr ⟨rfl, rfl⟩⟩

-- In an assembled strip whose ends show `s` and `t`, any other color that a tile shows is also
-- shown by a second tile, and by a tile that shows it at only one of its two ends. Tile number `i`
-- shows the side `β i`.
private theorem trail_of_feasible {E : List Link}
    (h : EdgeMatchingPuzzleFeasible (strip (E.map tile))) :
    ∃ (β : ℕ → Bool) (s t : ℕ), ∀ i e c, E[i]? = some e → Shows (β i) e c → c ≠ s → c ≠ t →
      (∃ i' e', i' ≠ i ∧ E[i']? = some e' ∧ Shows (β i') e' c) ∧
        ∃ i' e', E[i']? = some e' ∧ Shows (β i') e' c ∧
          pick (β i') e'.1 ≠ pick (β i') e'.2 := by
  obtain ⟨f, hf, k, hadj⟩ := (feasible_strip_iff _).mp h
  let L : Fin (E.map tile).length → ℕ := fun x => (rotate^[k x] (E.map tile)[f x]).2.2.2
  let R : Fin (E.map tile).length → ℕ := fun x => (rotate^[k x] (E.map tile)[f x]).2.1
  replace hadj : ∀ x x' : Fin (E.map tile).length, (x' : ℕ) = (x : ℕ) + 1 → R x = L x' := hadj
  have hside : ∀ x, ∃ b : Bool, ∃ e, E[(f x : ℕ)]? = some e ∧
      ((L x = pick b e.1 ∧ R x = pick b e.2) ∨ (L x = pick b e.2 ∧ R x = pick b e.1)) := by
    intro x
    have hx : (f x : ℕ) < E.length := (f x).isLt.trans_eq (List.length_map _)
    obtain ⟨b, hb⟩ := turned (k x) E[(f x : ℕ)]
    refine ⟨b, E[(f x : ℕ)], List.getElem?_eq_getElem hx, ?_⟩
    simpa only [L, R, Fin.getElem_fin, List.getElem_map] using hb
  choose side hside using hside
  let g := (Equiv.ofBijective f hf).symm
  let β : ℕ → Bool := fun i => if h : i < (E.map tile).length then side (g ⟨i, h⟩) else true
  have hβ : ∀ x, ∃ e, E[(f x : ℕ)]? = some e ∧ ((L x = pick (β (f x)) e.1 ∧
      R x = pick (β (f x)) e.2) ∨ (L x = pick (β (f x)) e.2 ∧ R x = pick (β (f x)) e.1)) := by
    intro x
    have hg : g (f x) = x := (Equiv.ofBijective f hf).symm_apply_apply x
    simpa only [β, (f x).isLt, ↓reduceDIte, Fin.eta, hg] using hside x
  have hshow : ∀ x c, (L x = c ∨ R x = c) ↔
      ∃ e, E[(f x : ℕ)]? = some e ∧ Shows (β (f x)) e c := by
    intro x c
    obtain ⟨e, he, h⟩ := hβ x
    simp only [he, Option.some.injEq, exists_eq_left']
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂, Shows]
    exact or_comm
  rcases Nat.eq_zero_or_pos (E.map tile).length with h0 | hpos
  · refine ⟨β, 0, 0, fun i e c he => ?_⟩
    rw [List.map_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero h0)] at he
    simp at he
  refine ⟨β, L ⟨0, hpos⟩, R ⟨(E.map tile).length - 1, by omega⟩, fun i e c he hc hs ht => ?_⟩
  obtain ⟨x, hx⟩ := hf.2 ⟨i, by simpa using (List.getElem?_eq_some_iff.1 he).1⟩
  obtain rfl : (f x : ℕ) = i := congrArg Fin.val hx
  replace hx := (hshow x c).mpr ⟨e, he, hc⟩
  constructor
  · -- The neighboring cell on the side of `c` shows `c` and holds another tile.
    have key : ∃ x', x' ≠ x ∧ (L x' = c ∨ R x' = c) := by
      rcases hx with hx | hx
      · have hx0 : (x : ℕ) ≠ 0 := fun h => hs (by rw [← hx]; congr 1; exact Fin.ext h)
        refine ⟨⟨x - 1, by omega⟩, fun h => ?_, .inr ?_⟩
        · have := congrArg Fin.val h
          simp only at this
          omega
        · rw [hadj _ x (by simp only; omega), hx]
      · have hx1 : (x : ℕ) + 1 < (E.map tile).length := by
          by_contra h
          exact ht (by rw [← hx]; congr 1; exact Fin.ext (by simp only; omega))
        exact ⟨⟨x + 1, hx1⟩, fun h => by simpa using congrArg Fin.val h,
          .inl (by rw [← hadj x _ rfl, hx])⟩
    obtain ⟨x', hne, hx'⟩ := key
    obtain ⟨e', he', hu⟩ := (hshow x' c).mp hx'
    exact ⟨f x', e', fun h => hne (hf.1 (Fin.ext h)), he', hu⟩
  · -- The first cell that reaches `c`.
    have back : ∀ m (hm : m < (E.map tile).length), L ⟨m, hm⟩ = c → ∃ x', R x' = c ∧ L x' ≠ c := by
      intro m
      induction m with
      | zero => exact fun hm h => absurd h.symm hs
      | succ m ih =>
        intro hm h
        by_cases hL : L ⟨m, by omega⟩ = c
        · exact ih _ hL
        · exact ⟨_, (hadj ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl).trans h, hL⟩
    have key : ∃ x', R x' = c ∧ L x' ≠ c := by
      by_cases hL : L x = c
      · exact back x x.isLt hL
      · exact ⟨x, hx.resolve_left hL, hL⟩
    obtain ⟨x', hR, hL⟩ := key
    obtain ⟨e', he', h⟩ := hβ x'
    obtain ⟨e'', he'', hu⟩ := (hshow x' c).mp (.inr hR)
    obtain rfl : e' = e'' := Option.some.inj (he'.symm.trans he'')
    refine ⟨f x', e', he', hu, ?_⟩
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [← h₁, ← h₂, hR]
    exacts [hL, hL.symm]

-- A walk from the color `x` to the color `y` through links, each with the side that it shows.
private def Walk : ℕ → List (Link × Bool) → ℕ → Prop
  | x, [], y => x = y
  | x, a :: l, y => pick a.2 a.1.1 = x ∧ Walk (pick a.2 a.1.2) l y

private theorem Walk.append {l l' : List (Link × Bool)} {x y z : ℕ} (h : Walk x l y)
    (h' : Walk y l' z) : Walk x (l ++ l') z := by
  induction l generalizing x with
  | nil => exact h ▸ h'
  | cons a l ih => exact ⟨h.1, ih h.2⟩

private theorem Walk.adj {l : List (Link × Bool)} {x y : ℕ} (h : Walk x l y) {i : ℕ}
    (hi : i + 1 < l.length) : pick l[i].2 l[i].1.2 = pick l[i + 1].2 l[i + 1].1.1 := by
  induction l generalizing x i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | succ i => exact ih h.2 (by simpa using hi)
    | zero =>
      cases l with
      | nil => simp at hi
      | cons a' l => exact h.2.1.symm

-- A walk through all the links, each once, assembles the strip.
private theorem feasible_of_walk {E : List Link} {l : List (Link × Bool)} {x y : ℕ}
    (hp : (l.map Prod.fst).Perm E) (hw : Walk x l y) :
    EdgeMatchingPuzzleFeasible (strip (E.map tile)) := by
  have hE : ∀ (E : List Link) (n : ℕ),
      List.Forall₂ (fun e (q : Link × ℕ) => e = q.1) E (E.zipIdx n) := by
    intro E
    induction E with
    | nil => exact fun _ => .nil
    | cons e E ih => exact fun n => .cons rfl (ih _)
  -- The links with their numbers, in the order of the walk.
  obtain ⟨w, hlw, hwE⟩ := List.perm_comp_forall₂ hp (hE E 0)
  have hwlen : (E.map tile).length = w.length := by simp [hwE.length_eq]
  have hllen : (E.map tile).length = l.length := by simpa [hwlen] using hlw.length_eq.symm
  have hget : ∀ p : Fin (E.map tile).length, E[(w[(p : ℕ)]'(p.isLt.trans_eq hwlen)).2]? =
      some (l[(p : ℕ)]'(p.isLt.trans_eq hllen)).1 := by
    intro p
    have h₁ := hlw.get (i := p) (p.isLt.trans_eq (hllen.trans (List.length_map _).symm))
      (p.isLt.trans_eq hwlen)
    rw [List.mem_zipIdx_iff_getElem?.mp (hwE.subset (List.getElem_mem _))]
    simpa using h₁.symm
  let f : Fin (E.map tile).length → Fin (E.map tile).length := fun p =>
    ⟨(w[(p : ℕ)]'(p.isLt.trans_eq hwlen)).2, by
      simpa using (List.getElem?_eq_some_iff.1 (hget p)).1⟩
  have hinj : Function.Injective f := by
    intro p p' he
    have hnd : (w.map Prod.snd).Nodup :=
      ((hwE.map Prod.snd).nodup_iff).mpr (List.nodup_zipIdx_map_snd E)
    have hlen := hwlen.trans (List.length_map (as := w) Prod.snd).symm
    have he' : (w.map Prod.snd)[(p : ℕ)]'(p.isLt.trans_eq hlen) =
        (w.map Prod.snd)[(p' : ℕ)]'(p'.isLt.trans_eq hlen) := by
      simpa [f] using congrArg Fin.val he
    exact Fin.ext (hnd.getElem_inj_iff.mp he')
  have htile : ∀ p, (E.map tile)[f p] = tile (l[(p : ℕ)]'(p.isLt.trans_eq hllen)).1 := by
    intro p
    obtain ⟨h₁, h₂⟩ := List.getElem?_eq_some_iff.1 (hget p)
    rw [Fin.getElem_fin, List.getElem_map, ← h₂]
  refine (feasible_strip_iff _).mpr ⟨f, Finite.injective_iff_bijective.mp hinj,
    fun p => if (l[(p : ℕ)]'(p.isLt.trans_eq hllen)).2 then 0 else 1, ?_⟩
  rintro p ⟨p', hp'⟩ hpp
  simp only at hpp
  subst hpp
  have h := hw.adj (i := p) (hp'.trans_eq hllen)
  rw [htile, htile]
  simp only
  generalize (l[(p : ℕ)]'(p.isLt.trans_eq hllen)) = a at h ⊢
  generalize (l[(p : ℕ) + 1]'(hp'.trans_eq hllen)) = a' at h ⊢
  obtain ⟨e, b⟩ := a
  obtain ⟨e', b'⟩ := a'
  cases b <;> cases b' <;> exact h

/-! ### The links of a formula -/

private theorem mem_occ {φ : CNF} {j x : ℕ} {b : Bool} :
    (j, x, b) ∈ occ φ ↔ ∃ C, φ[j]? = some C ∧ (x, b) ∈ C := by
  simp only [occ, List.mem_flatMap, List.mem_map, List.mem_zipIdx_iff_getElem?, Prod.exists,
    Prod.mk.injEq]
  constructor
  · rintro ⟨C, _, hC, _, _, hl, rfl, rfl, rfl⟩
    exact ⟨C, hC, hl⟩
  · rintro ⟨C, hC, hl⟩
    exact ⟨C, j, hC, x, b, hl, rfl, rfl, rfl⟩

private theorem mem_visits {φ : CNF} {v : ℕ} {q : Stop} :
    q ∈ visits φ v ↔ q.1 = false ∧ (q.2.1, v, q.2.2) ∈ occ φ := by
  obtain ⟨h, j, b⟩ := q
  simp only [visits, List.mem_flatMap, decide_eq_true_eq, List.mem_ite_nil_right,
    List.mem_singleton, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, _, ho, rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, ho⟩
  · rintro ⟨rfl, ho⟩
    exact ⟨j, v, b, ho, rfl, rfl, rfl, rfl⟩

private theorem pick_joint (b : Bool) (q : Stop) (i : ℕ) : pick b (joint (q, i)) =
    if q.1 then 0 else if b = q.2.2 then clauseColor q.2.1 else ownColor i := by
  obtain ⟨h, j, s⟩ := q
  cases h <;> cases s <;> cases b <;> rfl

private theorem joints_get {φ : CNF} {i : ℕ} {z : Joint} :
    (joints φ)[i]? = some z ↔ ∃ q, (route φ)[i]? = some q ∧ z = joint (q, i) := by
  simp only [joints, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Nat.zero_add,
    Option.map_eq_some_iff, Function.comp_apply]
  exact exists_congr fun q => and_congr_right fun _ => eq_comm

private theorem length_zip (φ : CNF) :
    (((0, 0) :: joints φ).zip (joints φ)).length = (route φ).length := by
  simp [joints]

-- The links of the clauses and of the ends follow those of the route.
private theorem links_tail (φ : CNF) (k : ℕ) : (links φ)[(route φ).length + k]? =
    ((List.range φ.length).map loop ++ [((1, 1), (0, 0)), ((0, 0), (2, 2))])[k]? := by
  rw [links, List.getElem?_append_right (by rw [length_zip]; omega), length_zip,
    Nat.add_sub_cancel_left]

-- Link number `i` of the route goes from joint number `i - 1`, or a hub if `i = 0`, to joint
-- number `i`.
private theorem links_get {φ : CNF} {i : ℕ} (hi : i < (route φ).length) :
    ∃ e q, (links φ)[i]? = some e ∧ (route φ)[i]? = some q ∧ e.2 = joint (q, i) ∧
      ((i = 0 ∧ e.1 = (0, 0)) ∨
        ∃ i' q', i = i' + 1 ∧ (route φ)[i']? = some q' ∧ e.1 = joint (q', i')) := by
  have hz : i < (((0, 0) :: joints φ).zip (joints φ)).length := by rwa [length_zip]
  have he := List.getElem?_eq_getElem hz
  obtain ⟨h₁, h₂⟩ := List.getElem?_zip_eq_some.mp he
  obtain ⟨q, hq, hq'⟩ := joints_get.mp h₂
  refine ⟨_, q, by rw [links, List.getElem?_append_left hz, he], hq, hq', ?_⟩
  cases i with
  | zero => exact .inl ⟨rfl, (Option.some.inj h₁).symm⟩
  | succ i =>
    obtain ⟨q', h₃, h₄⟩ := joints_get.mp (List.getElem?_cons_succ ▸ h₁)
    exact .inr ⟨i, q', rfl, h₃, h₄⟩

-- The links that show a given color: `0` is the color of the hubs, `1` and `2` occur on one link
-- each, and any other color comes from a clause link or from an occurrence next to the link.
private theorem shows_cases {φ : CNF} {i c : ℕ} {e : Link} {b : Bool}
    (h : (links φ)[i]? = some e) (hc : Shows b e c) :
    c = 0 ∨ (c < 3 ∧ i + 1 = (route φ).length + φ.length + c) ∨
      (∃ j, e = loop j ∧ c = clauseColor j) ∨
        (i < (route φ).length ∧ ∃ i' q, (route φ)[i']? = some q ∧ q.1 = false ∧
          (i = i' ∨ i = i' + 1) ∧ c = if b = q.2.2 then clauseColor q.2.1 else ownColor i') := by
  rcases lt_or_ge i (route φ).length with hi | hi
  · have hj : ∀ i' q, (route φ)[i']? = some q → (i = i' ∨ i = i' + 1) →
        pick b (joint (q, i')) = c → c = 0 ∨ ∃ i' q, (route φ)[i']? = some q ∧ q.1 = false ∧
          (i = i' ∨ i = i' + 1) ∧ c = if b = q.2.2 then clauseColor q.2.1 else ownColor i' := by
      intro i' q hq hi' hc
      rw [pick_joint] at hc
      cases h₀ : q.1 with
      | true => exact .inl (by simpa [h₀] using hc.symm)
      | false => exact .inr ⟨i', q, hq, h₀, hi', by simpa [h₀] using hc.symm⟩
    obtain ⟨e', q, he', hq, h₂, h₁⟩ := links_get hi
    obtain rfl : e = e' := Option.some.inj (h.symm.trans he')
    suffices h : c = 0 ∨ _ from h.imp_right fun h => .inr (.inr ⟨hi, h⟩)
    rcases hc with hc | hc
    · rcases h₁ with ⟨-, h₁⟩ | ⟨i', q', hi', hq', h₁⟩ <;> rw [h₁] at hc
      · exact .inl (by rw [← hc]; cases b <;> rfl)
      · exact hj i' q' hq' (.inr hi') hc
    · exact hj i q hq (.inl rfl) (h₂ ▸ hc)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [links_tail] at h
    rcases lt_or_ge k φ.length with hk | hk
    · rw [List.getElem?_append_left (by simpa using hk), List.getElem?_map,
        List.getElem?_range hk, Option.map_some, Option.some.injEq] at h
      subst h
      refine .inr (.inr (.inl ⟨k, rfl, ?_⟩))
      rcases hc with hc | hc <;> rw [← hc] <;> cases b <;> rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [List.getElem?_append_right (by simp), List.length_map, List.length_range,
        Nat.add_sub_cancel_left] at h
      match m, h with
      | 0, h =>
        obtain rfl := Option.some.inj h
        rcases hc with hc | hc
        · obtain rfl : 1 = c := by rw [← hc]; cases b <;> rfl
          exact .inr (.inl ⟨by omega, by omega⟩)
        · exact .inl (by rw [← hc]; cases b <;> rfl)
      | 1, h =>
        obtain rfl := Option.some.inj h
        rcases hc with hc | hc
        · exact .inl (by rw [← hc]; cases b <;> rfl)
        · obtain rfl : 2 = c := by rw [← hc]; cases b <;> rfl
          exact .inr (.inl ⟨by omega, by omega⟩)
      | m + 2, h => simp at h

/-! ### An assembled strip gives an assignment -/

-- If the two links at every occurrence show the same side, then so do all the links of one
-- variable.
private theorem exists_assignment (φ : CNF) (β : ℕ → Bool) : ∀ (V : List ℕ) (m : ℕ), V.Nodup →
    (∀ i q, (V.flatMap (stops φ))[i]? = some q → q.1 = false →
      i + 1 < (V.flatMap (stops φ)).length → β (m + i) = β (m + i + 1)) →
    ∃ σ : ℕ → Bool, ∀ i q, (V.flatMap (stops φ))[i]? = some q → q.1 = false →
      ∃ v ∈ V, (q.2.1, v, q.2.2) ∈ occ φ ∧ β (m + i) = σ v := by
  intro V
  induction V with
  | nil => exact fun m _ _ => ⟨fun _ => true, by simp⟩
  | cons v V ih =>
    intro m hnd htie
    obtain ⟨hv, hnd⟩ := List.nodup_cons.mp hnd
    have hsplit : (v :: V).flatMap (stops φ) =
        visits φ v ++ (true, 0, true) :: V.flatMap (stops φ) := by
      simp [stops]
    rw [hsplit] at htie ⊢
    simp only [List.length_append, List.length_cons] at htie
    have hlate : ∀ i, (visits φ v ++ (true, 0, true) :: V.flatMap (stops φ))[
        (visits φ v).length + 1 + i]? = (V.flatMap (stops φ))[i]? := by
      intro i
      rw [List.getElem?_append_right (by omega),
        show (visits φ v).length + 1 + i - (visits φ v).length = i + 1 by omega,
        List.getElem?_cons_succ]
    obtain ⟨σ, hσ⟩ := ih (m + ((visits φ v).length + 1)) hnd fun i q hq hq' hi => by
      have h := htie ((visits φ v).length + 1 + i) q ((hlate i).trans hq) hq' (by omega)
      rwa [← Nat.add_assoc m] at h
    have hconst : ∀ i ≤ (visits φ v).length, β (m + i) = β m := by
      intro i
      induction i with
      | zero => exact fun _ => rfl
      | succ i ihi =>
        intro hi
        have hq : (visits φ v ++ (true, 0, true) :: V.flatMap (stops φ))[i]? =
            some (visits φ v)[i] := by
          rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem]
        rw [← ihi (by omega), htie i _ hq (mem_visits.mp (List.getElem_mem _)).1 (by omega),
          Nat.add_assoc]
    refine ⟨Function.update σ v (β m), fun i q hq hq' => ?_⟩
    rcases lt_trichotomy i (visits φ v).length with hi | rfl | hi
    · rw [List.getElem?_append_left hi] at hq
      exact ⟨v, List.mem_cons_self, (mem_visits.mp (List.mem_of_getElem? hq)).2, by
        rw [hconst i hi.le, Function.update_self]⟩
    · rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq] at hq
      rw [← hq] at hq'
      cases hq'
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
      obtain ⟨v', hv', ho, hb⟩ := hσ i' q ((hlate i').symm.trans hq) hq'
      refine ⟨v', List.mem_cons_of_mem _ hv', ho, ?_⟩
      rw [Function.update_of_ne (fun h : v' = v => hv (h ▸ hv')), ← hb, Nat.succ_eq_add_one,
        Nat.add_assoc m]

private theorem sound {φ : CNF} (h : EdgeMatchingPuzzleFeasible (strip (puzzle φ))) :
    CNFSat φ := by
  obtain ⟨β, s, t, hb⟩ := trail_of_feasible h
  -- The colors `1` and `2` each occur on one tile only, so the ends of the strip show them.
  have hends : ∀ c, c ≠ 0 → c < 3 → c = s ∨ c = t := by
    intro c h0 h3
    have hc : ∃ i e, i + 1 = (route φ).length + φ.length + c ∧ (links φ)[i]? = some e ∧
        Shows (β i) e c := by
      have he := fun k => (links_tail φ (φ.length + k)).trans
        (List.getElem?_append_right (by simp))
      simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left] at he
      obtain rfl | rfl : c = 1 ∨ c = 2 := by omega
      · exact ⟨_, _, by omega, he 0, .inl (by cases β _ <;> rfl)⟩
      · exact ⟨_, _, by omega, he 1, .inr (by cases β _ <;> rfl)⟩
    obtain ⟨i, e, hi, he, hc⟩ := hc
    by_contra hne
    rw [not_or] at hne
    obtain ⟨⟨i', e', hi', he', hc'⟩, -⟩ := hb i e c he hc hne.1 hne.2
    rcases shows_cases he' hc' with h | ⟨-, h⟩ | ⟨j, -, h⟩ | ⟨-, _, _, _, _, _, h⟩
    · exact h0 h
    · omega
    · unfold clauseColor at h
      omega
    · unfold clauseColor ownColor at h
      split_ifs at h <;> omega
  have hinner : ∀ c, 3 ≤ c → c ≠ s ∧ c ≠ t := by
    have h1 := hends 1 (by omega) (by omega)
    have h2 := hends 2 (by omega) (by omega)
    omega
  -- The two links at an occurrence show the same side, since only they have its own color.
  have htie : ∀ i q, (route φ)[i]? = some q → q.1 = false → i + 1 < (route φ).length →
      β i = β (i + 1) := by
    intro i q hq hq' hi
    have hown := hinner (ownColor i) (by unfold ownColor; omega)
    have hother : ∀ {i' e'}, (links φ)[i']? = some e' → Shows (β i') e' (ownColor i) →
        (i' = i ∨ i' = i + 1) ∧ β i' ≠ q.2.2 := by
      intro i' e' he' hc
      rcases shows_cases he' hc with h | ⟨h, -⟩ | ⟨j, -, h⟩ | ⟨-, k, q', hk, -, hi', h⟩ <;>
        simp only [ownColor, clauseColor] at h
      · omega
      · omega
      · omega
      · split_ifs at h with hs
        · omega
        · obtain rfl : i = k := by omega
          obtain rfl : q = q' := Option.some.inj (hq.symm.trans hk)
          exact ⟨hi', hs⟩
    -- If one of the two links shows the own color, then so does the other.
    have hmove : ∀ {i' e'}, (links φ)[i']? = some e' → Shows (β i') e' (ownColor i) →
        ∃ i'', i'' ≠ i' ∧ (i'' = i ∨ i'' = i + 1) ∧ β i'' ≠ q.2.2 := by
      intro i' e' he' hc
      obtain ⟨⟨i'', e'', hne, he'', hc''⟩, -⟩ := hb _ _ _ he' hc hown.1 hown.2
      exact ⟨i'', hne, hother he'' hc''⟩
    have hpick : ∀ {b : Bool}, b ≠ q.2.2 → pick b (joint (q, i)) = ownColor i := by
      intro b hb'
      rw [pick_joint, hq', ite_eq_right (by simp), ite_eq_right hb']
    by_cases hs : β i = q.2.2
    · by_contra hne
      obtain ⟨e, q', he, -, -, ⟨h, -⟩ | ⟨i', q'', hi', hq'', h₁⟩⟩ := links_get hi
      · omega
      · obtain rfl : i = i' := by omega
        obtain rfl : q = q'' := Option.some.inj (hq.symm.trans hq'')
        obtain ⟨i'', h, rfl | rfl, h'⟩ :=
          hmove he (.inl (h₁ ▸ hpick fun h => hne (hs.trans h.symm)))
        exacts [h' hs, h rfl]
    · obtain ⟨e, q', he, hq'', h₂, -⟩ := links_get (Nat.lt_of_succ_lt hi)
      obtain rfl : q = q' := Option.some.inj (hq.symm.trans hq'')
      obtain ⟨i'', h, rfl | rfl, h'⟩ := hmove he (.inr (h₂ ▸ hpick hs))
      · exact absurd rfl h
      · rw [Bool.eq_not.mpr hs, Bool.eq_not.mpr h']
  obtain ⟨σ, hσ⟩ := exists_assignment φ β (vars φ) 0 (List.nodup_dedup _) fun i q hq hq' hi => by
    simpa using htie i q hq hq' hi
  -- Some link shows the color of a clause at only one end, so it is next to a true literal.
  refine ⟨σ, fun C hC => ?_⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hC
  have hjlt := (List.getElem?_eq_some_iff.1 hj).1
  have hl : (links φ)[(route φ).length + j]? = some (loop j) := by
    rw [links_tail, List.getElem?_append_left (by simpa using hjlt), List.getElem?_map,
      List.getElem?_range hjlt, Option.map_some]
  have hc := hinner (clauseColor j) (by unfold clauseColor; omega)
  obtain ⟨-, i, e, he, hc', hne⟩ := hb _ _ (clauseColor j) hl
    (.inl (by cases β _ <;> rfl)) hc.1 hc.2
  rcases shows_cases he hc' with h | ⟨h, -⟩ | ⟨j', rfl, -⟩ | ⟨hlt, k, q, hk, hk', hi, h⟩
  · unfold clauseColor at h
    omega
  · unfold clauseColor at h
    omega
  · exact absurd rfl hne
  · unfold clauseColor ownColor at h
    split_ifs at h with hs
    · obtain rfl : j = q.2.1 := by omega
      have hs' : β k = q.2.2 := by
        rcases hi with rfl | rfl
        · exact hs
        · rw [htie k q hk hk' hlt, hs]
      obtain ⟨v, -, ho, hv⟩ := hσ k q hk hk'
      obtain ⟨C', hC', hl⟩ := mem_occ.mp ho
      obtain rfl : C = C' := Option.some.inj (hj.symm.trans hC')
      exact ⟨v, q.2.2, hl, by rw [← hv, Nat.zero_add, hs']⟩
    · omega

/-! ### An assignment assembles the strip -/

-- The links of a piece of the route that starts at stop number `i` and follows the joint `z`.
private def chain : Joint → List Stop → ℕ → List Link
  | _, [], _ => []
  | z, q :: B, i => (z, joint (q, i)) :: chain (joint (q, i)) B (i + 1)

private theorem chain_eq (z : Joint) (B : List Stop) (i : ℕ) :
    chain z B i = (z :: (B.zipIdx i).map joint).zip ((B.zipIdx i).map joint) := by
  induction B generalizing z i with
  | nil => rfl
  | cons q B ih => rw [chain, ih, List.zipIdx_cons, List.map_cons, List.zip_cons_cons]

private theorem chain_append (B B' : List Stop) (z : Joint) (i : ℕ) :
    chain z (B ++ (true, 0, true) :: B') i =
      chain z (B ++ [(true, 0, true)]) i ++ chain (0, 0) B' (i + (B.length + 1)) := by
  induction B generalizing z i with
  | nil => rfl
  | cons q B ih =>
    simp only [List.cons_append, chain, ih, List.length_cons]
    rw [show i + 1 + (B.length + 1) = i + (B.length + 1 + 1) by omega]

private theorem walk_chain (b : Bool) (B : List Stop) (z : Joint) (i : ℕ) :
    Walk (pick b z) ((chain z (B ++ [(true, 0, true)]) i).map fun e => (e, b)) 0 := by
  induction B generalizing z i with
  | nil => exact ⟨rfl, by cases b <;> rfl⟩
  | cons q B ih => exact ⟨rfl, ih _ _⟩

private theorem mem_chain {q : Stop} : ∀ {B : List Stop} (z : Joint) (i : ℕ), q ∈ B →
    ∃ e ∈ chain z B i, ∃ i', e.2 = joint (q, i') := by
  intro B
  induction B with
  | nil => simp
  | cons q' B ih =>
    intro z i h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, i, rfl⟩
    · obtain ⟨e, he, h⟩ := ih (joint (q', i)) (i + 1) h
      exact ⟨e, List.mem_cons_of_mem _ he, h⟩

-- The links of the route form a walk from hub to hub if each shows the side given by the value of
-- its variable. The walk passes through the color of the clause of every true literal.
private theorem exists_walk (φ : CNF) (σ : ℕ → Bool) : ∀ (V : List ℕ) (i : ℕ),
    ∃ l : List (Link × Bool), Walk 0 l 0 ∧
      l.map Prod.fst = chain (0, 0) (V.flatMap (stops φ)) i ∧
        ∀ o ∈ occ φ, o.2.1 ∈ V → σ o.2.1 = o.2.2 → ∃ a ∈ l, pick a.2 a.1.2 = clauseColor o.1 := by
  intro V
  induction V with
  | nil => exact fun i => ⟨[], rfl, rfl, by simp⟩
  | cons v V ih =>
    intro i
    obtain ⟨l, hw, hl, hv⟩ := ih (i + ((visits φ v).length + 1))
    have hw₀ := walk_chain (σ v) (visits φ v) (0, 0) i
    rw [show pick (σ v) (0, 0) = 0 by cases σ v <;> rfl] at hw₀
    refine ⟨_, hw₀.append hw, ?_, fun o ho hoV hσ => ?_⟩
    · rw [show (v :: V).flatMap (stops φ) = visits φ v ++ (true, 0, true) :: V.flatMap (stops φ) by
        simp [stops], chain_append _ (V.flatMap _), List.map_append, hl, List.map_map]
      congr 1
      exact List.map_id _
    · by_cases hov : o.2.1 = v
      · subst hov
        have hq : ((false, o.1, o.2.2) : Stop) ∈ stops φ o.2.1 :=
          List.mem_append_left _ (mem_visits.mpr ⟨rfl, ho⟩)
        obtain ⟨e, he, i', hi'⟩ := mem_chain (0, 0) i hq
        refine ⟨(e, σ o.2.1), List.mem_append_left _ (List.mem_map_of_mem he), ?_⟩
        simp [hi', pick_joint, hσ]
      · obtain ⟨a, ha, h⟩ := hv o ho ((List.mem_cons.mp hoV).resolve_left hov) hσ
        exact ⟨a, List.mem_append_right _ ha, h⟩

private theorem Walk.insert {a : Link × Bool} {l₂ : List (Link × Bool)} {j y : ℕ}
    (hj : pick a.2 a.1.2 = clauseColor j) : ∀ {l₁ : List (Link × Bool)} {x : ℕ},
      Walk x (l₁ ++ a :: l₂) y → Walk x (l₁ ++ a :: (loop j, true) :: l₂) y := by
  intro l₁
  induction l₁ with
  | nil => exact fun h => ⟨h.1, hj.symm, show Walk (clauseColor j) l₂ y from hj ▸ h.2⟩
  | cons b l₁ ih => exact fun h => ⟨h.1, ih h.2⟩

private theorem insert_loops {x y : ℕ} : ∀ (js : List ℕ) (l : List (Link × Bool)), Walk x l y →
    (∀ j ∈ js, ∃ a ∈ l, pick a.2 a.1.2 = clauseColor j) →
    ∃ l' : List (Link × Bool), Walk x l' y ∧
      (l'.map Prod.fst).Perm (js.map loop ++ l.map Prod.fst) := by
  intro js
  induction js with
  | nil => exact fun l hw _ => ⟨l, hw, .rfl⟩
  | cons j js ih =>
    intro l hw h
    obtain ⟨a, ha, hj⟩ := h j List.mem_cons_self
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
    obtain ⟨l', hl', hp⟩ := ih _ (hw.insert hj) fun j' hj' => by
      obtain ⟨a', ha', h'⟩ := h j' (List.mem_cons_of_mem _ hj')
      refine ⟨a', ?_, h'⟩
      simp only [List.mem_append, List.mem_cons] at ha' ⊢
      tauto
    refine ⟨l', hl', hp.trans (List.perm_iff_count.mpr fun e => ?_)⟩
    simp only [List.map_append, List.map_cons, List.count_append, List.count_cons]
    ring

private theorem complete {φ : CNF} (h : CNFSat φ) :
    EdgeMatchingPuzzleFeasible (strip (puzzle φ)) := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨l, hw, hl, hv⟩ := exists_walk φ σ (vars φ) 0
  have hw₀ : Walk 1 ((((1, 1), (0, 0)), true) :: (l ++ [(((0, 0), (2, 2)), true)])) 2 :=
    ⟨rfl, hw.append ⟨rfl, rfl⟩⟩
  obtain ⟨l', hw', hp⟩ := insert_loops (List.range φ.length) _ hw₀ fun j hj => by
    have hj' := List.mem_range.mp hj
    obtain ⟨x, b, hx, hb⟩ := hσ φ[j] (List.getElem_mem hj')
    have ho : (j, x, b) ∈ occ φ := mem_occ.mpr ⟨_, List.getElem?_eq_getElem hj', hx⟩
    obtain ⟨a, ha, h⟩ := hv _ ho
      (List.mem_dedup.mpr (List.mem_reverse.mpr (List.mem_map_of_mem ho))) hb
    exact ⟨a, by simp [ha], h⟩
  refine feasible_of_walk (hp.trans (List.perm_iff_count.mpr fun e => ?_)) hw'
  have hz : ((0, 0) :: joints φ).zip (joints φ) = chain (0, 0) ((vars φ).flatMap (stops φ)) 0 :=
    (chain_eq _ _ _).symm
  simp only [List.map_cons, List.map_append, List.map_nil, hl, links, hz, List.count_append,
    List.count_cons, List.count_nil]
  ring

/-! ### The reduction -/

open MonotoneThreeSat (MonotoneThreeSatInstance MonotoneThreeSatFeasible monotoneThreeSatDec)

-- Whether an instance of MONOTONE 3-SAT is well-formed.
private def check (i : MonotoneThreeSatInstance) : Bool :=
  i.2.all fun C => decide (C.length = 3) && (C.all (fun l => decide (l.1 < i.1)) &&
    (C.all (fun l => l.2) || C.all fun l => !l.2))

-- Malformed instances and undecodable bit strings go to the empty list of tiles, which is not
-- well-formed.
private def reduce (x : List Bool) : OneByNEdgeMatchingPuzzleInstance :=
  (bitDecode (α := MonotoneThreeSatInstance) x).elim [] fun i =>
    if check i then puzzle i.2 else []

private theorem check_iff (i : MonotoneThreeSatInstance) :
    check i = true ↔ MonotoneThreeSat.WellFormed i := by
  simp [check, MonotoneThreeSat.WellFormed, List.all_eq_true]

private theorem feasible_iff {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i) :
    MonotoneThreeSatFeasible i ↔ CNFSat i.2 := by
  constructor
  · rintro ⟨a, -, h⟩
    refine ⟨fun x => a.getD x false, fun C hC => ?_⟩
    obtain ⟨l, hl, h⟩ := h C hC
    exact ⟨l.1, l.2, hl, h⟩
  · rintro ⟨σ, h⟩
    refine ⟨(List.range i.1).map σ, by simp, fun C hC => ?_⟩
    obtain ⟨x, b, hx, hb⟩ := h C hC
    refine ⟨(x, b), hx, ?_⟩
    change ((List.range i.1).map σ).getD x false = b
    rw [List.getD_eq_getElem _ _ (by simpa using (hw C hC).2.1 _ hx)]
    simpa using hb

private theorem reduce_correct (x : List Bool) :
    monotoneThreeSatDec x = oneByNEdgeMatchingPuzzleDec (bitEncode (reduce x)) := by
  simp only [monotoneThreeSatDec, oneByNEdgeMatchingPuzzleDec, bitDecode_bitEncode, reduce]
  cases bitDecode (α := MonotoneThreeSatInstance) x with
  | none => simp [WellFormed]
  | some i =>
    refine decide_eq_decide.mpr ?_
    by_cases hc : check i = true
    · have hw := (check_iff i).mp hc
      have hne : WellFormed (puzzle i.2) := by simp [WellFormed, puzzle, links]
      simp only [Option.elim_some, ite_eq_left hc, hw, hne, true_and, feasible_iff hw]
      exact ⟨complete, sound⟩
    · simp [WellFormed, ← check_iff, hc]

/-! ### Polynomial time -/

section Poly

open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul natEq natLt const singleton cons listMap
  listFlatMap listFlatMapIdx)

private theorem polyNot {α : Type} [BitstringEncoding α] {p : α → Bool} (hp : PolyRaw p) :
    PolyRaw fun a => !p a :=
  PolyRaw.boolOp (fun a _ => !a) hp hp

private theorem polyAll {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ] {h : α → List δ}
    {p : α → δ → Bool} (hh : PolyRaw h) (hp : PolyRaw fun q : α × δ => p q.1 q.2) :
    PolyRaw fun a => (h a).all (p a) := by
  have h₁ : PolyRaw fun a => ((h a).flatMap fun d => if p a d then [] else [true]).length :=
    (listFlatMap (f := fun a d => if p a d then [] else [true]) hh
      (PolyRaw.ite hp PolyRaw.nil (const [true]))).comp PolyRaw.length
  refine ((h₁.pair (const 0)).comp natEq).congr fun a => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.length_eq_zero_iff, List.flatMap_eq_nil_iff,
    List.all_eq_true]
  refine forall₂_congr fun d _ => ?_
  cases p a d <;> simp

private theorem polyOcc : PolyRaw occ := by
  have h : PolyRaw fun p : CNF × (CNFClause × ℕ) => p.2.1.map fun l => (p.2.2, l) :=
    listMap (h := fun p : CNF × (CNFClause × ℕ) => p.2.1) (f := fun p l => (p.2.2, l)) snd_fst
      (pair (fst.comp snd_snd) snd)
  exact listFlatMapIdx (h := fun φ : CNF => φ) (f := fun _ q => q.1.map fun l => (q.2, l))
    PolyRaw.id h

-- The distinct elements of a list are gathered by a left fold.
private theorem polyDedup : PolyRaw fun l : List ℕ => l.reverse.dedup := by
  let add (p : List ℕ × ℕ) : List ℕ :=
    if p.1.all fun y => !decide (p.2 = y) then p.2 :: p.1 else p.1
  have hadd : PolyRaw add :=
    PolyRaw.ite (polyAll (h := fun p : List ℕ × ℕ => p.1) (p := fun p y => !decide (p.2 = y)) fst
      (polyNot ((pair (fst.comp snd) snd).comp natEq))) (cons snd fst) fst
  have hlen : ∀ l acc : List ℕ, (bitEncode (l.foldl (fun acc x => add (acc, x)) acc)).length ≤
      (bitEncode acc).length + (bitEncode l).length := by
    intro l
    induction l with
    | nil => exact fun acc => Nat.le_add_right _ _
    | cons a l ih =>
      intro acc
      have h : (bitEncode (add (acc, a))).length ≤
          (delimit (bitEncode a)).length + (bitEncode acc).length := by
        dsimp only [add]
        split
        · rw [PolyRaw.encode_cons, List.length_append]
        · exact Nat.le_add_left _ _
      have := ih (add (acc, a))
      rw [List.foldl_cons, PolyRaw.encode_cons, List.length_append]
      omega
  refine ((pair (const []) PolyRaw.id).comp (PolyRaw.foldl hadd Polynomial.X fun acc l => ?_)).congr
    fun l => ?_
  · have := hlen l acc
    rw [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
    omega
  · simp [add, List.dedup, List.pwFilter, List.foldr_reverse]

private theorem polyRoute : PolyRaw route := by
  have hv : PolyRaw vars := (listMap (h := occ) (f := fun _ (o : ℕ × ℕ × Bool) => o.2.1) polyOcc
    (snd.comp snd_fst)).comp polyDedup
  have hs : PolyRaw fun p : CNF × ℕ => visits p.1 p.2 :=
    listFlatMap (h := fun p : CNF × ℕ => occ p.1)
      (f := fun p o => if decide (o.2.1 = p.2) then [(false, o.1, o.2.2)] else [])
      (fst.comp polyOcc) (PolyRaw.ite ((pair (snd.comp snd_fst) (fst.comp snd)).comp natEq)
        (singleton (pair (const false) (pair snd_fst (snd.comp snd_snd)))) PolyRaw.nil)
  exact listFlatMap (h := vars) (f := stops) hv (hs.append (const [(true, 0, true)]))

private theorem polyClauseColor : PolyRaw clauseColor :=
  natAdd (natMul (const 2) PolyRaw.id) (const 3)

private theorem polyJoints : PolyRaw joints := by
  have hc : PolyRaw fun q : Stop × ℕ => clauseColor q.1.2.1 :=
    (fst.comp snd_fst).comp polyClauseColor
  have ho : PolyRaw fun q : Stop × ℕ => ownColor q.2 := natAdd (natMul (const 2) snd) (const 4)
  have hj : PolyRaw joint := PolyRaw.ite (fst.comp fst) (const (0, 0))
    (PolyRaw.ite (fst.comp snd_snd) (pair hc ho) (pair ho hc))
  exact listMap (h := fun φ => (route φ).zipIdx) (f := fun _ q => joint q)
    (polyRoute.comp PolyRaw.zipIdx) (snd.comp hj)

private theorem polyPuzzle : PolyRaw puzzle := by
  have hz : PolyRaw fun φ => ((0, 0) :: joints φ).zip (joints φ) :=
    (pair (cons (const (0, 0)) polyJoints) polyJoints).comp PolyRaw.zip
  have hp : PolyRaw loop :=
    pair (pair polyClauseColor polyClauseColor) (pair polyClauseColor polyClauseColor)
  have hl : PolyRaw fun φ : CNF => (List.range φ.length).map loop :=
    listMap (h := fun φ : CNF => List.range φ.length) (f := fun _ j => loop j) PolyRaw.rangeLength
      (snd.comp hp)
  have ht : PolyRaw tile := pair snd_snd (pair snd_fst (pair (fst.comp snd) (fst.comp fst)))
  exact listMap (h := links) (f := fun _ e => tile e) (hz.append (hl.append (const _)))
    (snd.comp ht)

private theorem polyCheck : PolyRaw check := by
  refine polyAll (h := fun i : MonotoneThreeSatInstance => i.2)
    (p := fun i C => decide (C.length = 3) && (C.all (fun l => decide (l.1 < i.1)) &&
      (C.all (fun l => l.2) || C.all fun l => !l.2))) snd ?_
  refine PolyRaw.boolOp and ((pair (snd.comp PolyRaw.length) (const 3)).comp natEq)
    (PolyRaw.boolOp and ?_ (PolyRaw.boolOp or ?_ ?_))
  · exact polyAll (h := fun q : MonotoneThreeSatInstance × CNFClause => q.2)
      (p := fun q l => decide (l.1 < q.1.1)) snd
      ((pair snd_fst (fst.comp (fst.comp fst))).comp natLt)
  · exact polyAll (h := fun q : MonotoneThreeSatInstance × CNFClause => q.2)
      (p := fun _ l => l.2) snd snd_snd
  · exact polyAll (h := fun q : MonotoneThreeSatInstance × CNFClause => q.2)
      (p := fun _ l => !l.2) snd (polyNot snd_snd)

private theorem polyReduce : IsPolyTime fun x => bitEncode (reduce x) :=
  (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat (polyCanonical_list
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_list
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_bool))))
    (PolyRaw.ite polyCheck (snd.comp polyPuzzle) PolyRaw.nil) []).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

end Poly

/-- **SAT reduces to 1 × n EDGE-MATCHING PUZZLE.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Bosboom, Demaine, Demaine, Hesterberg, Manurangsi, and
Yodpinyanee (2017), Definition 3 and Theorem 1; Ebbesen, Fischer, and Witt (2011). -/
public theorem satDec_polyManyOneRed_oneByNEdgeMatchingPuzzle :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec oneByNEdgeMatchingPuzzleDec :=
  (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
      ⟨fun x => bitEncode (reduce x), polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.OneByNEdgeMatchingPuzzle
