/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HypergraphPlanarSupportDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# SAT reduces to planar support of a hypergraph

The proof below is derived here. The historical credits of the statement refer to
D. S. Johnson and H. O. Pollak, *Hypergraph planarity and the complexity of drawing Venn
diagrams*, Journal of Graph Theory 11(3) (1987), 309–325, abstract (not read; unverified), and
K. Buchin, M. van Kreveld, H. Meijer, B. Speckmann and K. Verbeek, *On planar supports for
hypergraphs*, Journal of Graph Algorithms and Applications 15(4) (2011), 533–549, abstract
(not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.HypergraphPlanarSupport

open SimpleGraph

/-! ### The drawing, independently of the vertex labels -/

private abbrev Grid := ℤ × ℤ

private noncomputable def pt (a : Grid) : ℝ × ℝ := (a.1, a.2)

private def turn (a b c : Grid) :=
  (b.2 - a.2) * (c.1 - a.1) - (c.2 - a.2) * (b.1 - a.1)

-- The signs on the endpoints of an open segment meeting a line must be strictly
-- opposite, unless the whole segment lies on the line.
private def Split (x y : ℤ) : Prop :=
  x < 0 ∧ 0 < y ∨ y < 0 ∧ 0 < x ∨ x = 0 ∧ y = 0

private theorem split_of_combo {x y : ℤ} {t : ℝ} (h : 0 < t) (h' : t < 1)
    (he : (1 - t) * x + t * y = 0) : Split x y := by
  have h₁ := sub_pos.mpr h'
  have neg (hx : x < 0) : 0 < y := by
    have ht := mul_neg_of_pos_of_neg h₁ (show (x : ℝ) < 0 by exact_mod_cast hx)
    have := pos_of_mul_pos_right (show 0 < t * y by linarith) h.le
    exact_mod_cast this
  have pos (hx : 0 < x) : y < 0 := by
    have ht := mul_pos h₁ (show (0 : ℝ) < x by exact_mod_cast hx)
    have := neg_of_mul_neg_right (show t * y < 0 by linarith) h.le
    exact_mod_cast this
  rcases lt_trichotomy x 0 with hx | hx | hx
  · exact .inl ⟨hx, neg hx⟩
  · subst x
    exact .inr (.inr ⟨rfl, by simpa [h.ne'] using he⟩)
  · exact .inr (.inl ⟨pos hx, hx⟩)

private theorem combo_turn {a b c d : Grid} {p : ℝ × ℝ} {t : ℝ}
    (hx : p.1 = (pt a).1 + t * ((pt b).1 - (pt a).1))
    (hy : p.2 = (pt a).2 + t * ((pt b).2 - (pt a).2))
    (hp : p ∈ Segment (pt c) (pt d)) :
    (1 - t) * turn c d a + t * turn c d b = 0 := by
  obtain ⟨s, _, _, hu, hv⟩ := hp
  simp only [pt] at hx hy hu hv
  unfold turn
  push_cast
  linear_combination ((d.2 : ℝ) - c.2) * (hu - hx) - ((d.1 : ℝ) - c.1) * (hv - hy)

private def Overlap (a b c d : ℤ) : Prop :=
  (a < b → a < c ∨ a < d) ∧ (a < b → c < b ∨ d < b) ∧
  (a = b → (c ≤ a ∨ d ≤ a) ∧ (a ≤ c ∨ a ≤ d))

private theorem overlap {a b c d : ℤ} {t s : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : (a : ℝ) + t * (b - (a : ℝ)) = c + s * (d - (c : ℝ))) :
    Overlap a b c d := by
  let p := (a : ℝ) + t * (b - (a : ℝ))
  have hl : (c : ℝ) ≤ p ∨ (d : ℝ) ≤ p := by
    unfold p; rw [h]
    rcases le_total (c : ℝ) d with he | he
    · exact .inl (le_add_of_nonneg_right (mul_nonneg hs (sub_nonneg.mpr he)))
    · right; nlinarith
  have hu : p ≤ c ∨ p ≤ d := by
    unfold p; rw [h]
    rcases le_total (c : ℝ) d with he | he
    · right; nlinarith
    · exact .inl (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr he)))
  refine ⟨fun hab => ?_, fun hab => ?_, fun hab => ?_⟩
  · have ha : (a : ℝ) < p := lt_add_of_pos_right _
      (mul_pos ht (sub_pos.mpr (by exact_mod_cast hab)))
    exact_mod_cast hu.imp (ha.trans_le ·) (ha.trans_le ·)
  · have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have hb : p < b := by unfold p; nlinarith
    exact_mod_cast hl.imp (·.trans_lt hb) (·.trans_lt hb)
  · subst b
    simp only [p, sub_self, mul_zero, add_zero] at hu hl
    exact_mod_cast And.intro hl hu

-- A necessary test for the open segment ab to meet the closed segment cd. All
-- non-horizontal edges point upwards, and horizontal edges point right.
private def Hit (a b c d : Grid) : Prop :=
  Split (turn c d a) (turn c d b) ∧
  (turn a b c = 0 ∨ turn a b d = 0 ∨ Split (turn a b c) (turn a b d)) ∧
  Overlap a.2 b.2 c.2 d.2 ∧ (a.2 = b.2 → Overlap a.1 b.1 c.1 d.1)

private theorem hit_of_mem {a b c d : Grid} {p : ℝ × ℝ}
    (h : p ∈ Segment (pt a) (pt b)) (h' : p ∈ Segment (pt c) (pt d))
    (hne : p ∉ ({pt a, pt b} : Set (ℝ × ℝ))) : Hit a b c d := by
  obtain ⟨t, ht, ht', hx, hy⟩ := h
  have h₁ : 0 < t := ht.lt_of_ne fun he => hne (Or.inl (Prod.ext
    (by simpa [← he] using hx) (by simpa [← he] using hy)))
  have h₂ : t < 1 := ht'.lt_of_ne fun he => hne (Or.inr (Prod.ext
    (by simpa [he] using hx) (by simpa [he] using hy)))
  refine ⟨split_of_combo h₁ h₂ (combo_turn hx hy h'), ?_⟩
  obtain ⟨s, hs, hs', hu, hv⟩ := h'
  refine ⟨?_, overlap h₁ h₂ hs hs' (hy.symm.trans hv), fun _ =>
    overlap h₁ h₂ hs hs' (hx.symm.trans hu)⟩
  have he := combo_turn (a := c) (b := d) (c := a) (d := b) hu hv ⟨t, ht, ht', hx, hy⟩
  rcases hs.eq_or_lt with h | h
  · left; simpa [← h] using he
  rcases hs'.eq_or_lt with h' | h'
  · right; left; simpa [h'] using he
  exact .inr (.inr (split_of_combo h h' he))

private def lower (i : ℕ) : Grid := (12 + 9 * i, 1)
private def upper (j : ℕ) : Grid := (12 + 2 * j, 2)
private def bottom : Grid := (0, 0)
private def apex : Grid := (9, 3)
private def roof : Grid := (0, 4)

-- The middle edges run monotonically from left to right: if i increases then j
-- cannot decrease. Only the extreme lower vertices connect to the roof and apex.
private inductive Bar (n : ℕ) : Grid → Grid → Prop
  | low (i : ℕ) (hi : i < 2 * n) : Bar n (lower i) (lower (i + 1))
  | high (j : ℕ) (hj : j < 3 * n) : Bar n (upper j) (upper (j + 1))
  | fan (i : ℕ) (hi : i ≤ 2 * n) : Bar n bottom (lower i)
  | spoke (j : ℕ) (hj : j ≤ 3 * n) : Bar n (upper j) apex
  | mid (i j : ℕ) (hi : i ≤ 2 * n) (hj : j ≤ 3 * n)
      (h : 2 * j ≤ 3 * i) (h' : 3 * i ≤ 2 * j + 4) : Bar n (lower i) (upper j)
  | side (i : ℕ) (hi : i = 0 ∨ i = 2 * n) : Bar n (lower i) apex
  | outer (i : ℕ) (hi : i = 0 ∨ i = 2 * n) : Bar n (lower i) roof
  | tip : Bar n apex roof
  | base : Bar n bottom roof

set_option maxHeartbeats 2000000 in
-- Check the 81 pairs of edge types. Since all heights are fixed, the determinants
-- reduce to linear inequalities in the two indices and the strip length.
private theorem bars_eq {n : ℕ} (hn : 0 < n) {a b c d : Grid}
    (hab : Bar n a b) (hcd : Bar n c d) (h : Hit a b c d) : a = c ∧ b = d := by
  cases hab <;> cases hcd <;>
    simp only [Hit, Split, turn, Overlap, lower, upper, apex, bottom, roof,
      Prod.mk.injEq] at h ⊢ <;>
    norm_num at h <;> norm_num <;> omega

private theorem flip_mem {p a b : ℝ × ℝ} (h : p ∈ Segment a b) : p ∈ Segment b a := by
  obtain ⟨t, ht, ht', hx, hy⟩ := h
  exact ⟨1 - t, by linarith, by linarith, by linarith, by linarith⟩

private def Link (n : ℕ) (a b : Grid) := Bar n a b ∨ Bar n b a

private theorem link_meet {n : ℕ} (hn : 0 < n) {a b c d : Grid}
    (hab : Link n a b) (hcd : Link n c d) {p : ℝ × ℝ}
    (hp : p ∈ Segment (pt a) (pt b)) (hp' : p ∈ Segment (pt c) (pt d))
    (hne : p ∉ ({pt a, pt b} : Set (ℝ × ℝ))) : a = c ∧ b = d ∨ a = d ∧ b = c := by
  have hne' : p ∉ ({pt b, pt a} : Set (ℝ × ℝ)) := by rwa [Set.pair_comm]
  rcases hab with hab | hab <;> rcases hcd with hcd | hcd
  · exact .inl (bars_eq hn hab hcd (hit_of_mem hp hp' hne))
  · exact .inr (bars_eq hn hab hcd (hit_of_mem hp (flip_mem hp') hne))
  · exact .inr (bars_eq hn hab hcd (hit_of_mem (flip_mem hp) hp' hne')).symm
  · exact .inl (bars_eq hn hab hcd (hit_of_mem (flip_mem hp) (flip_mem hp') hne')).symm

private def drawing (n : ℕ) (f : ℕ → Grid) : SimpleGraph (Fin (5 * n + 5)) :=
  SimpleGraph.fromRel fun x y => Link n (f x) (f y)

private theorem drawing_planar {n : ℕ} (hn : 0 < n) {f : ℕ → Grid} (hf : Function.Injective f) :
    (drawing n f).IsPlanar := by
  have hi : Function.Injective (fun x : Fin (5 * n + 5) => pt (f x)) := by
    intro x y h
    apply Fin.ext (hf (show f x = f y from Prod.ext ?_ ?_))
    · simpa [pt] using congrArg Prod.fst h
    · simpa [pt] using congrArg Prod.snd h
  have edge {x y : Fin (5 * n + 5)} (h : (drawing n f).Adj x y) : Link n (f x) (f y) := by
    rw [drawing, fromRel_adj] at h
    exact h.2.elim id Or.symm
  have ends {x y z w : Fin (5 * n + 5)} (h : (drawing n f).Adj x y)
      (h' : (drawing n f).Adj z w) (hne : ({x, y} : Set _) ≠ {z, w})
      {p : ℝ × ℝ} (hp : p ∈ Segment (pt (f x)) (pt (f y)))
      (hp' : p ∈ Segment (pt (f z)) (pt (f w))) : p ∈ ({pt (f x), pt (f y)} : Set _) := by
    by_contra hnot
    apply hne
    rcases link_meet hn (edge h) (edge h') hp hp' hnot with ⟨he, he'⟩ | ⟨he, he'⟩
    · rw [Fin.ext (hf he), Fin.ext (hf he')]
    · rw [Fin.ext (hf he), Fin.ext (hf he'), Set.pair_comm]
  exact .inr ⟨_, hi, fun _ _ h => hi.ne h.ne, fun _ _ _ _ h h' hne _ hp =>
    ⟨ends h h' hne hp.1 hp.2, ends h' h hne.symm hp.2 hp.1⟩⟩

/-! ### The hyperedges -/

open Cslib.Complexity.DenseSAT

-- 0 and 1 are the bottom and top hubs; 2 closes the drawing. Successive blocks share
-- two boundary vertices. At the last boundary there is no further port or literal pair.
private def floorAt (i : ℕ) := 5 * i + 3
private def rail (i : ℕ) := 5 * i + 4
private def port (i : ℕ) := 5 * i + 5
private def lit (i : ℕ) (b : Bool) := 5 * i + 6 + b.toNat

-- Each request (x,y,z) forces a neighbour of x in {y,z}. When y ≠ z the edge yz is
-- required separately. Thus triples let us exchange the two literals of a variable.
private abbrev Request := ℕ × ℕ × ℕ
private def pair (x y : ℕ) : Request := (x, y, y)
private def choiceAt (x i : ℕ) : Request := (x, lit i false, lit i true)
private def vertices (r : Request) := [r.1, r.2.1, r.2.2]

private def border (n : ℕ) : List Request :=
  [pair 0 (floorAt 0), pair 1 (rail 0), pair (floorAt 0) (rail 0),
   pair 1 (floorAt 0), pair 1 (floorAt n), pair 2 (floorAt 0), pair 2 (floorAt n),
   pair 1 2, pair 0 2]

private def cell (i : ℕ) : List Request :=
  [pair 0 (port i), pair 0 (floorAt (i + 1)), pair 1 (lit i false), pair 1 (lit i true),
   pair 1 (rail (i + 1)), pair (floorAt i) (port i), pair (port i) (floorAt (i + 1)),
   pair (rail i) (port i), pair (floorAt (i + 1)) (rail (i + 1)),
   pair (lit i false) (floorAt (i + 1)), pair (lit i true) (floorAt (i + 1)),
   pair (lit i false) (lit i true), choiceAt (rail i) i, choiceAt (port i) i,
   choiceAt (rail (i + 1)) i]

private def requests (n : ℕ) := border n ++ (List.range n).flatMap cell

private def literals (n : ℕ) (c : Clause) := (List.range n).flatMap fun i =>
  if c[i]? == some (some true) then [lit i true, port i]
  else if c[i]? == some (some false) then [lit i false, port i] else []

private def clauseEdge (n : ℕ) (c : Clause) := 0 :: 1 :: literals n c

private def instanceOf (n : ℕ) (φ : CNF) : HypergraphPlanarSupportInstance :=
  (5 * n + 5, (requests n).map vertices ++ φ.map (clauseEdge n))

private theorem mem_literals {n v : ℕ} {c : Clause} : v ∈ literals n c ↔
    ∃ i < n, ∃ b, c[i]? = some (some b) ∧ (v = lit i b ∨ v = port i) := by
  simp only [literals, List.mem_flatMap, List.mem_range]
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  rcases h : c[i]? with _ | _ | b
  · simp
  · simp
  · cases b <;> simp

private theorem wf (n : ℕ) (φ : CNF) : WellFormed (instanceOf n φ) := by
  intro c hc
  change c ∈ (requests n).map vertices ++ φ.map (clauseEdge n) at hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    refine ⟨by simp [vertices], fun v hv => ?_⟩
    change v < 5 * n + 5
    rcases List.mem_append.mp hr with h | h
    · simp only [border, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [vertices, pair, floorAt, rail] at hv <;> omega
    · obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
      rw [List.mem_range] at hi
      simp only [cell, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;>
        simp [vertices, pair, choiceAt, floorAt, rail, port, lit] at hv <;> omega
  · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
    refine ⟨by simp [clauseEdge], fun v hv => ?_⟩
    change v < 5 * n + 5
    simp only [clauseEdge, List.mem_cons, mem_literals] at hv
    rcases hv with rfl | rfl | ⟨i, hi, b, _, hv⟩
    · omega
    · omega
    · cases b <;> simp [lit, port] at hv <;> omega

/-! ### Connectivity as constancy of predicates across edges -/

private def Solid (R : ℕ → ℕ → Prop) (c : List ℕ) :=
  ∀ P : ℕ → Prop, (∀ x ∈ c, ∀ y ∈ c, R x y → (P x ↔ P y)) →
    ∀ x ∈ c, ∀ y ∈ c, P x ↔ P y

private def edge {m : ℕ} (G : SimpleGraph (Fin m)) (x y : ℕ) :=
  ∃ u v : Fin m, u.val = x ∧ v.val = y ∧ G.Adj u v

private theorem solid_of_connected {m : ℕ} {G : SimpleGraph (Fin m)} {c : List ℕ}
    (hw : ∀ v ∈ c, v < m) (hc : (G.induce (hyperedgeSet m c)).Connected) :
    Solid (edge G) c := by
  intro P h x hx y hy
  let a : hyperedgeSet m c := ⟨⟨x, hw x hx⟩, hx⟩
  let b : hyperedgeSet m c := ⟨⟨y, hw y hy⟩, hy⟩
  have aux {i j : hyperedgeSet m c} (w : (G.induce (hyperedgeSet m c)).Walk i j) :
      P i.val.val ↔ P j.val.val := by
    induction w with
    | nil => rfl
    | @cons u v _ huv _ ih => exact (h _ u.property _ v.property ⟨_, _, rfl, rfl, huv⟩).trans ih
  exact aux (hc a b).some

private theorem connected_of_solid {n : ℕ} {f : ℕ → Grid} {c : List ℕ}
    (hne : c ≠ []) (hw : ∀ v ∈ c, v < 5 * n + 5)
    (hc : Solid (fun x y => Link n (f x) (f y)) c) :
    ((drawing n f).induce (hyperedgeSet (5 * n + 5) c)).Connected := by
  let S := hyperedgeSet (5 * n + 5) c
  let G := (drawing n f).induce S
  let v (x) (hx : x ∈ c) : S := ⟨⟨x, hw x hx⟩, hx⟩
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil c hne
  refine G.connected_iff_exists_forall_reachable.mpr ⟨v x hx, fun b => ?_⟩
  let a := v x hx
  let P (i : ℕ) := ∃ hi : i ∈ c, G.Reachable a (v i hi)
  have step {i j} (hi : i ∈ c) (hj : j ∈ c) (h : Link n (f i) (f j)) :
      G.Reachable (v i hi) (v j hj) := by
    by_cases he : i = j
    · subst j; exact .refl _
    apply Adj.reachable
    change (drawing n f).Adj _ _
    rw [drawing, fromRel_adj]
    exact ⟨fun h => he (congrArg Fin.val h), .inl h⟩
  have hP : P b.val.val := by
    refine (hc P ?_ _ a.property _ b.property).mp ⟨a.property, .refl _⟩
    intro i hi j hj h
    have r := step hi hj h
    exact ⟨fun ⟨_, e⟩ => ⟨hj, e.trans r⟩, fun ⟨_, e⟩ => ⟨hi, e.trans r.symm⟩⟩
  exact hP.choose_spec

/-! ### Drawing a support from a satisfying assignment -/

-- Within each cell the true literal is the left one. Only it sees the port.
private def place (a : ℕ → Bool) (x : ℕ) : Grid :=
  if x = 0 then bottom else if x = 1 then apex else if x = 2 then roof else
  let i := (x - 3) / 5
  if x = floorAt i then lower (2 * i) else if x = rail i then upper (3 * i) else
  if x = port i then lower (2 * i + 1) else
  upper (3 * i + if x = lit i (a i) then 1 else 2)

private theorem places (a : ℕ → Bool) (i : ℕ) :
    place a (floorAt i) = lower (2 * i) ∧ place a (rail i) = upper (3 * i) ∧
    place a (port i) = lower (2 * i + 1) ∧
    ∀ b, place a (lit i b) = upper (3 * i + if b = a i then 1 else 2) := by
  have h (b : Bool) : (lit i b - 3) / 5 = i := by cases b <;> simp [lit] <;> omega
  refine ⟨?_, ?_, ?_, fun b => ?_⟩ <;>
    simp only [place, h, show (floorAt i - 3) / 5 = i by unfold floorAt; omega,
      show (rail i - 3) / 5 = i by unfold rail; omega,
      show (port i - 3) / 5 = i by unfold port; omega]
  · simp [floorAt]
  · simp [rail, floorAt]
  · simp [rail, floorAt, port]
  · cases b <;> cases ha : a i <;> simp [rail, floorAt, port, lit]

private theorem place_cases (a : ℕ → Bool) (x : ℕ) :
    (x = 0 ∧ place a x = bottom) ∨ (x = 1 ∧ place a x = apex) ∨
    (x = 2 ∧ place a x = roof) ∨ ∃ i, (x = floorAt i ∧ place a x = lower (2 * i)) ∨
      (x = port i ∧ place a x = lower (2 * i + 1)) ∨
      (x = rail i ∧ place a x = upper (3 * i)) ∨
      (x = lit i (a i) ∧ place a x = upper (3 * i + 1)) ∨
      (x = lit i (!a i) ∧ place a x = upper (3 * i + 2)) := by
  by_cases h : x = 0 ∨ x = 1 ∨ x = 2
  · rcases h with rfl | rfl | rfl
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  let i := (x - 3) / 5
  refine .inr (.inr (.inr ⟨i, ?_⟩))
  obtain ⟨hc, hs, hr, hl⟩ := places a i
  have hx : x = floorAt i ∨ x = port i ∨ x = rail i ∨ x = lit i (a i) ∨ x = lit i (!a i) := by
    cases a i <;> simp [floorAt, port, rail, lit, i] <;> omega
  rcases hx with e | e | e | e | e <;> rw [e]
  · exact .inl ⟨rfl, hc⟩
  · exact .inr (.inl ⟨rfl, hr⟩)
  · exact .inr (.inr (.inl ⟨rfl, hs⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, by simp [hl]⟩)))
  · exact .inr (.inr (.inr (.inr ⟨rfl, by simp [hl]⟩)))

private theorem place_injective (a : ℕ → Bool) : Function.Injective (place a) := by
  intro x y he
  rcases place_cases a x with ⟨ex, hx⟩ | ⟨ex, hx⟩ | ⟨ex, hx⟩ |
    ⟨i, ⟨ex, hx⟩ | ⟨ex, hx⟩ | ⟨ex, hx⟩ | ⟨ex, hx⟩ | ⟨ex, hx⟩⟩ <;>
    rcases place_cases a y with ⟨ey, hy⟩ | ⟨ey, hy⟩ | ⟨ey, hy⟩ |
      ⟨j, ⟨ey, hy⟩ | ⟨ey, hy⟩ | ⟨ey, hy⟩ | ⟨ey, hy⟩ | ⟨ey, hy⟩⟩ <;>
    rw [hx, hy] at he <;> simp [bottom, apex, roof, lower, upper] at he <;>
    first | omega | (have hij : i = j := (by omega); rw [ex, ey, hij])

private def sees (a : ℕ → Bool) (n x y : ℕ) := Link n (place a x) (place a y)

private theorem solid_pair {R : ℕ → ℕ → Prop} {x y} (h : R x y) :
    Solid R (vertices (pair x y)) := by
  intro P hp
  have e := hp x (by simp [pair, vertices]) y (by simp [pair, vertices]) h
  simp [pair, vertices, e]

private theorem solid_choice {a : ℕ → Bool} {n i x : ℕ} (hi : i < n)
    (h : sees a n x (lit i false) ∨ sees a n x (lit i true)) :
    Solid (sees a n) (vertices (choiceAt x i)) := by
  intro P hp
  have hl : sees a n (lit i false) (lit i true) := by
    unfold sees
    rw [(places a i).2.2.2, (places a i).2.2.2]
    cases a i
    · exact .inl (.high (3 * i + 1) (by omega))
    · exact .inr (.high (3 * i + 1) (by omega))
  have e := hp _ (by simp [vertices, choiceAt]) _ (by simp [vertices, choiceAt]) hl
  have ex : P x ↔ P (lit i true) := by
    rcases h with h | h
    · exact (hp x (by simp [vertices, choiceAt]) _ (by simp [vertices, choiceAt]) h).trans e
    · exact hp x (by simp [vertices, choiceAt]) _ (by simp [vertices, choiceAt]) h
  simp [vertices, choiceAt, ex, e]

private theorem hub_links (a : ℕ → Bool) {n i : ℕ} (hi : i < n) (b : Bool) :
    sees a n 0 (port i) ∧ sees a n 1 (lit i b) ∧ sees a n (port i) (lit i (a i)) := by
  obtain ⟨_, _, hr, hl⟩ := places a i
  unfold sees
  simp only [hr, hl, ↓reduceIte]
  exact ⟨.inl (.fan _ (by omega)), .inr (.spoke _ (by split <;> omega)),
    .inl (.mid _ _ (by omega) (by omega) (by omega) (by omega))⟩

private theorem solid_border (a : ℕ → Bool) (n : ℕ) :
    ∀ r ∈ border n, Solid (sees a n) (vertices r) := by
  simp only [border, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
    and_true]
  refine ⟨solid_pair ?_, solid_pair ?_, solid_pair ?_, solid_pair ?_, solid_pair ?_,
    solid_pair ?_, solid_pair ?_, solid_pair ?_, solid_pair ?_⟩ <;>
    simp only [sees, (places a 0).1, (places a 0).2.1, (places a n).1]
  exacts [.inl (.fan _ (by omega)), .inr (.spoke _ (by omega)),
    .inl (.mid _ _ (by omega) (by omega) (by omega) (by omega)), .inr (.side _ (by omega)),
    .inr (.side _ (by omega)), .inr (.outer _ (by omega)), .inr (.outer _ (by omega)),
    .inl .tip, .inl .base]

private theorem solid_cell (a : ℕ → Bool) {n i : ℕ} (hi : i < n) :
    ∀ r ∈ cell i, Solid (sees a n) (vertices r) := by
  obtain ⟨hc, hs, hr, hl⟩ := places a i
  obtain ⟨hc', hs', _⟩ := places a (i + 1)
  have horiz : sees a n (lit i false) (lit i true) := by
    unfold sees; rw [hl, hl]; cases a i
    · exact .inl (.high (3 * i + 1) (by omega))
    · exact .inr (.high (3 * i + 1) (by omega))
  have both (b) : sees a n (lit i b) (floorAt (i + 1)) := by
    unfold sees; rw [hl, hc']
    exact .inr (.mid _ _ (by omega) (by split <;> omega) (by split <;> omega) (by split <;> omega))
  have choose (x : ℕ) (b : Bool) (h : sees a n x (lit i b)) :
      Solid (sees a n) (vertices (choiceAt x i)) := by
    apply solid_choice hi
    cases b <;> tauto
  simp only [cell, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
    and_true]
  refine ⟨solid_pair (hub_links a hi true).1, solid_pair ?_, solid_pair (hub_links a hi false).2.1,
    solid_pair (hub_links a hi true).2.1, solid_pair ?_, solid_pair ?_, solid_pair ?_,
    solid_pair ?_, solid_pair ?_, solid_pair (both false), solid_pair (both true), solid_pair horiz,
    choose _ (a i) ?_, choose _ _ (hub_links a hi true).2.2, choose _ (!a i) ?_⟩
  all_goals simp only [sees, hc, hs, hr, hl, hc', hs', Bool.not_eq_self, ↓reduceIte,
    Nat.mul_add, Nat.mul_one]
  · exact .inl (.fan _ (by omega))
  · exact .inr (.spoke _ (by omega))
  · exact .inl (.low (2 * i) (by omega))
  · exact .inl (.low (2 * i + 1) (by omega))
  · exact .inr (.mid (2 * i + 1) (3 * i) (by omega) (by omega) (by omega) (by omega))
  · exact .inl (.mid (2 * i + 2) (3 * i + 3) (by omega) (by omega) (by omega) (by omega))
  · exact .inl (.high (3 * i) (by omega))
  · exact .inr (.high (3 * i + 2) (by omega))

private theorem solid_clause (a : ℕ → Bool) {n : ℕ} {c : Clause}
    (h : ∃ i < n, c[i]? = some (some (a i))) : Solid (sees a n) (clauseEdge n c) := by
  intro P hP
  have h0 : 0 ∈ clauseEdge n c := by simp [clauseEdge]
  have h1 : 1 ∈ clauseEdge n c := by simp [clauseEdge]
  have e : P 0 ↔ P 1 := by
    obtain ⟨i, hi, h⟩ := h
    have hr : port i ∈ clauseEdge n c := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (mem_literals.mpr ⟨i, hi, a i, h, .inr rfl⟩))
    have hl : lit i (a i) ∈ clauseEdge n c := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (mem_literals.mpr ⟨i, hi, a i, h, .inl rfl⟩))
    obtain ⟨hb, ht, hm⟩ := hub_links a hi (a i)
    exact (hP _ h0 _ hr hb).trans ((hP _ hr _ hl hm).trans (hP _ h1 _ hl ht).symm)
  have all (v) (hv : v ∈ clauseEdge n c) : P 0 ↔ P v := by
    have hv' := hv
    simp only [clauseEdge, List.mem_cons, mem_literals] at hv
    rcases hv with rfl | rfl | ⟨i, hi, b, _, rfl | rfl⟩
    · rfl
    · exact e
    · exact e.trans (hP _ h1 _ hv' (hub_links a hi b).2.1)
    · exact hP _ h0 _ hv' (hub_links a hi b).1
  exact fun x hx y hy => (all x hx).symm.trans (all y hy)

private theorem feasible {w : List Bool} (h : SAT w) :
    HypergraphPlanarSupportFeasible (instanceOf (w.length + 1) (decodeCNF w)) := by
  obtain ⟨xs, hx⟩ := h
  let a (i : ℕ) := xs[i]?.getD false
  let n := w.length + 1
  refine ⟨drawing n (place a), drawing_planar (Nat.succ_pos _) (place_injective a), fun c hc => ?_⟩
  have hw := wf n (decodeCNF w) c hc
  refine connected_of_solid hw.1 hw.2 ?_
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_append.mp hr with hr | hr
    · exact solid_border a n r hr
    obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp hr
    exact solid_cell a (List.mem_range.mp hi) r h
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  obtain ⟨i, b, hi, hb⟩ := hx d hd
  apply solid_clause
  have hlen := length_le_of_mem_decodeAux w [] d hd
  have hlt := (List.getElem?_eq_some_iff.mp hi).choose
  exact ⟨i, by simp at hlen; omega, by simpa [a, hb] using hi⟩

/-! ### No other edges can occur in a planar support -/

private def paid (f : Request → Bool) (r : Request) : Sym2 ℕ :=
  s(r.1, if f r then r.2.2 else r.2.1)

private theorem paid_pair (f : Request → Bool) (x y : ℕ) : paid f (pair x y) = s(x, y) := by
  unfold paid
  cases f (pair x y) <;> rfl

private theorem paid_choice (f : Request → Bool) (x i : ℕ) :
    paid f (choiceAt x i) = s(x, lit i (f (choiceAt x i))) := by
  unfold paid
  cases f (choiceAt x i) <;> rfl

private theorem lit_bounds (i : ℕ) (b : Bool) : 5 * i + 6 ≤ lit i b ∧ lit i b ≤ 5 * i + 7 := by
  cases b <;> simp [lit]

set_option maxHeartbeats 1500000 in
-- The fifteen charges give 105 comparisons, each in both endpoint orders.
private theorem cell_nodup (f : Request → Bool) (i : ℕ) : ((cell i).map (paid f)).Nodup := by
  have hl := lit_bounds i (f (choiceAt (rail i) i))
  have hm := lit_bounds i (f (choiceAt (port i) i))
  have hr := lit_bounds i (f (choiceAt (rail (i + 1)) i))
  simp only [cell, List.map_cons, List.map_nil, paid_pair, paid_choice, List.nodup_cons,
    List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, and_true,
    not_or, Sym2.eq_iff]
  simp only [lit, rail, port, floorAt, Bool.toNat_false, Bool.toNat_true] at hl hm hr ⊢
  repeat' apply And.intro
  all_goals omega

-- The larger endpoint of every charge identifies the cell. No cell uses the roof
-- or an edge from the upper hub to a lower boundary vertex.
private theorem cell_range (f : Request → Bool) {i x y : ℕ}
    (h : s(x, y) ∈ (cell i).map (paid f)) :
    5 * i + 4 < max x y ∧ max x y ≤ 5 * i + 9 ∧ x ≠ 2 ∧ y ≠ 2 ∧
    (x = 1 → y ≠ floorAt (i + 1)) := by
  have hl := lit_bounds i (f (choiceAt (rail i) i))
  have hm := lit_bounds i (f (choiceAt (port i) i))
  have hr := lit_bounds i (f (choiceAt (rail (i + 1)) i))
  simp only [cell, List.map_cons, List.map_nil, paid_pair, paid_choice, List.mem_cons,
    List.not_mem_nil, or_false, Sym2.eq_iff] at h
  simp only [lit, rail, port, floorAt, Bool.toNat_false, Bool.toNat_true] at hl hm hr h ⊢
  omega

private theorem charges_nodup (f : Request → Bool) {n : ℕ} (hn : 0 < n) :
    ((requests n).map (paid f)).Nodup := by
  rw [requests, List.map_append, List.map_flatMap]
  apply List.Nodup.append
  · simp only [border, List.map_cons, List.map_nil, paid_pair, List.nodup_cons, List.nodup_nil,
      List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, and_true, not_or,
      Sym2.eq_iff, floorAt, rail]
    repeat' apply And.intro
    all_goals omega
  · apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => cell_nodup f i, List.nodup_range.imp ?_⟩
    intro i j hne e hi hj
    induction e using Sym2.ind with
    | _ x y =>
      have := cell_range f (i := i) hi
      have := cell_range f (i := j) hj
      omega
  · intro e he he'
    obtain ⟨i, hi, hi'⟩ := List.mem_flatMap.mp he'
    rw [List.mem_range] at hi
    simp only [border, List.map_cons, List.map_nil, paid_pair, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      have h := cell_range f (i := i) hi' <;> simp [floorAt, rail] at h <;> omega

private theorem charges_length (f : Request → Bool) (n : ℕ) :
    ((requests n).map (paid f)).length = 15 * n + 9 := by
  have cells : ((List.range n).flatMap cell).length = 15 * n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      change 15 * n + 15 = _
      omega
  rw [List.length_map, requests, List.length_append, cells, Nat.add_comm]
  rfl

private theorem exhaustive {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin (5 * n + 5))}
    (hp : G.IsPlanar) (f : Request → Bool)
    (hf : ∀ r ∈ requests n, edge G r.1 (if f r then r.2.2 else r.2.1)) :
    ∀ x y, edge G x y → s(x, y) ∈ (requests n).map (paid f) := by
  classical
  let E := G.edgeFinset.image (Sym2.map Fin.val)
  have mem {x y} (h : edge G x y) : s(x, y) ∈ E := by
    obtain ⟨u, v, rfl, rfl, h⟩ := h
    exact Finset.mem_image.mpr ⟨s(u, v), mem_edgeFinset.mpr h, rfl⟩
  have eq : ((requests n).map (paid f)).toFinset = E := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      exact mem (hf r hr)
    · have h := (IsPlanar.degree_sum_bounds G hp (by simp)).1
      rw [G.sum_degrees_eq_twice_card_edges, Fintype.card_fin] at h
      rw [List.toFinset_card_of_nodup (charges_nodup f hn), charges_length]
      exact Finset.card_image_le.trans (by omega)
  intro x y h
  apply List.mem_toFinset.mp
  rw [eq]
  exact mem h

private theorem cross_only (f : Request → Bool) {n x y i j : ℕ} {b : Bool}
    (hx : x = 0 ∨ x = port i) (hy : y = 1 ∨ y = lit j b)
    (h : s(x, y) ∈ (requests n).map (paid f)) :
    y = lit j b ∧ b = f (choiceAt (port j) j) := by
  rw [requests, List.map_append, List.map_flatMap] at h
  have hj := lit_bounds j b
  unfold port at hx
  rcases List.mem_append.mp h with h | h
  · simp only [border, List.map_cons, List.map_nil, paid_pair, List.mem_cons, List.not_mem_nil,
      or_false, Sym2.eq_iff, floorAt, rail] at h
    omega
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp h
  have hl := lit_bounds k (f (choiceAt (rail k) k))
  have hm := lit_bounds k (f (choiceAt (port k) k))
  have hr := lit_bounds k (f (choiceAt (rail (k + 1)) k))
  simp only [cell, List.map_cons, List.map_nil, paid_pair, paid_choice,
    List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff] at hk
  have key : j = k ∧ y = lit j b ∧ lit j b = lit k (f (choiceAt (port k) k)) := by
    simp only [lit, rail, port, floorAt, Bool.toNat_false, Bool.toNat_true] at hl hm hr hj hy hk ⊢
    omega
  obtain ⟨rfl, hy', he⟩ := key
  refine ⟨hy', ?_⟩
  cases b <;> cases hb : f (choiceAt (port j) j) <;> simp [hb, lit] at he ⊢

private theorem cut {m : ℕ} {G : SimpleGraph (Fin m)} {c : List ℕ} (h : Solid (edge G) c)
    (P : ℕ → Prop) {u v} (hu : u ∈ c) (hv : v ∈ c) (h₁ : P u) (h₂ : ¬P v) :
    ∃ x ∈ c, ∃ y ∈ c, edge G x y ∧ P x ∧ ¬P y := by
  by_contra! he
  apply h₂
  refine (h P ?_ _ hu _ hv).mp h₁
  intro x hx y hy hxy
  refine ⟨he x hx y hy hxy, he y hy x hx ?_⟩
  obtain ⟨a, b, rfl, rfl, hab⟩ := hxy
  exact ⟨b, a, rfl, rfl, hab.symm⟩

private theorem sound {n : ℕ} (hn : 0 < n) {φ : CNF}
    (h : HypergraphPlanarSupportFeasible (instanceOf n φ)) : ∃ a, cnfSat φ a := by
  classical
  obtain ⟨G, hp, hc⟩ := h
  have solid (c) (h : c ∈ (instanceOf n φ).2) :=
    solid_of_connected (wf n φ c h).2 (hc c h)
  let f (r : Request) := decide (edge G r.1 r.2.2)
  have pay (r) (hr : r ∈ requests n) : edge G r.1 (if f r then r.2.2 else r.2.1) := by
    have hs := solid (vertices r) (List.mem_append_left _ (List.mem_map_of_mem hr))
    have hne : r.1 ≠ r.2.1 := by
      rcases List.mem_append.mp hr with h | h
      · simp only [border, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [pair, floorAt, rail]
      · obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
        simp only [cell, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl <;> simp [pair, choiceAt, floorAt, rail, port, lit] <;> omega
    obtain ⟨_, _, y, hy, he, rfl, hne'⟩ := cut hs (fun x => r.1 = x)
      (by simp [vertices]) (by simp [vertices]) rfl hne
    simp only [vertices, List.mem_cons, List.not_mem_nil, or_false] at hy
    by_cases ht : edge G r.1 r.2.2
    · simp [f, ht]
    · rcases hy with h | h | h
      · exact (hne' h.symm).elim
      · simpa [f, ht, h] using he
      · exact (ht (h ▸ he)).elim
  have cover := exhaustive hn hp f pay
  refine ⟨List.ofFn (fun i : Fin n => f (choiceAt (port i) i)), fun c h => ?_⟩
  have hs := solid (clauseEdge n c) (List.mem_append_right _ (List.mem_map_of_mem h))
  let P (x : ℕ) := x = 0 ∨ ∃ i, x = port i
  obtain ⟨x, _, y, hy, he, hx, hny⟩ := cut hs P (u := 0) (v := 1)
    (by simp [clauseEdge]) (by simp [clauseEdge]) (.inl rfl) (by simp [P, port])
  obtain ⟨i, hi⟩ : ∃ i, x = 0 ∨ x = port i := by
    rcases hx with hx | ⟨i, hx⟩
    · exact ⟨0, .inl hx⟩
    · exact ⟨i, .inr hx⟩
  simp only [clauseEdge, List.mem_cons, mem_literals] at hy
  rcases hy with rfl | rfl | ⟨j, hj, b, hb, rfl | rfl⟩
  · exact (hny (.inl rfl)).elim
  · have := (cross_only f (j := 0) (b := false) hi (.inl rfl) (cover _ _ he)).1
    contradiction
  · have ha := (cross_only f hi (.inr rfl) (cover _ _ he)).2
    exact ⟨j, b, hb, by simp [hj, ha]⟩
  · exact (hny (.inr ⟨j, rfl⟩)).elim

/-! ### Polynomial time on dense SAT inputs -/

open ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameMap
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap delimit_eq)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode polySize)

private abbrev Bits := List Bool
private def frames (xs : List Bits) := (xs.map delimit).flatten

-- Make a Boolean incidence matrix for a given sign. Every slot is a one-bit frame,
-- and every row is framed again. The extra final row holds the unterminated suffix.
private def row (b : Bool) (c : Clause) := frames (c.map fun l => [l == some b])

private def scanPair (b : Bool) : Option Bool → Bool → Option Bool × Bits
  | none, x => (some x, [])
  | some false, false => (none, [false])
  | some x, y => (none, [true, true, true, x && ((!y) == b), true, false])

private def matrix (b : Bool) := scan (scanPair b) (fun _ => [false]) none

private theorem matrix_spec (b : Bool) (w : Bits) (c : Clause) :
    ∃ t, (row b c.reverse).flatMap (fun z => [true, z]) ++ matrix b w =
      frames (((decodeAux w c).map (row b)) ++ [t]) := by
  induction w, c using decodeAux.induct with
  | case1 w c ih =>
    obtain ⟨t, ht⟩ := ih
    have he : matrix b w = frames ((decodeAux w []).map (row b) ++ [t]) := ht
    refine ⟨t, ?_⟩
    change _ ++ ([false] ++ matrix b w) = _
    rw [← List.append_assoc, ← delimit_eq, he, decodeAux]
    rfl
  | case2 w c ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t, ?_⟩
    simpa [matrix, scan, scanPair, row, frames, decodeAux, delimit] using ht
  | case3 s w c ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t, ?_⟩
    simpa [matrix, scan, scanPair, row, frames, decodeAux, delimit] using ht
  | case4 w c h₁ h₂ h₃ =>
    refine ⟨row b c.reverse, ?_⟩
    have last : matrix b w = [false] ∧ decodeAux w c = [] := by
      rcases w with _ | ⟨x, _ | ⟨y, w⟩⟩
      · exact ⟨rfl, rfl⟩
      · cases x <;> exact ⟨rfl, rfl⟩
      · cases x <;> cases y <;> grind
    rw [last.1, ← delimit_eq, last.2]
    simp [frames]

private def lookup (b : Bool) (w : Bits) (j i : ℕ) :=
  (frameAt (encodeNat i) (frameAt (encodeNat j) (matrix b w))).headD false

private theorem lookup_eq (b : Bool) (w : Bits) (j i : ℕ) (hj : j < (decodeCNF w).length) :
    lookup b w j i = ((decodeCNF w)[j][i]? == some (some b)) := by
  have atIndex (k : ℕ) (xs : List Bits) : frameAt (encodeNat k) (frames xs) = xs[k]?.getD [] := by
    simp [frameAt, frames, undelimitBlocks_flatten_delimit, decode_encodeNat,
      List.getD_eq_getElem?_getD]
  obtain ⟨t, ht⟩ := matrix_spec b w []
  change matrix b w = frames ((decodeCNF w).map (row b) ++ [t]) at ht
  rw [lookup, ht, atIndex, List.getElem?_append_left (by simpa using hj),
    List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
    row, atIndex, List.getElem?_map]
  cases (decodeCNF w)[j][i]? <;> simp

private theorem count_poly :
    IsPolyTime (fun w : Bits => List.replicate (decodeCNF w).length false) := by
  have marks : IsPolyTime frameMarks := polyScan _ _ _
  have mat : IsPolyTime (matrix true) := polyScan _ _ _
  have h := ((mat.comp marks).comp polyTail).comp (polySize Polynomial.X)
  convert h using 2 with w
  obtain ⟨t, ht⟩ := matrix_spec true w []
  change matrix true w = frames ((decodeCNF w).map (row true) ++ [t]) at ht
  simp only [Function.comp_apply, ht, frames, frameMarks_frames]
  simp

-- A small interface for emitting nested lists with the target's canonical encoding.
private def Emit {α : Type} [BitstringEncoding α] (x : Bits → α) :=
  IsPolyTime (fun s => bitEncode (x s))

private theorem emitConst {α : Type} [BitstringEncoding α] (x : α) : Emit (fun _ => x) :=
  polyConst _

private theorem emitCons {α : Type} [BitstringEncoding α] {x : Bits → α} {xs : Bits → List α}
    (hx : Emit x) (hxs : Emit xs) : Emit (fun s => x s :: xs s) := by
  simp only [Emit, bitEncode_cons]
  exact polyPack hx hxs

private theorem emitAppend {α : Type} [BitstringEncoding α] {xs ys : Bits → List α}
    (hx : Emit xs) (hy : Emit ys) : Emit (fun s => xs s ++ ys s) := by
  simp only [Emit, bitEncode_eq_flatMap, List.flatMap_append] at hx hy ⊢
  exact polyAppend hx hy

private theorem emitRange {α : Type} [BitstringEncoding α] {n : Bits → ℕ}
    {f : Bits → ℕ → List α} (hn : IsPolyTime (fun s => List.replicate (n s) false))
    (hf : Emit (fun s => f (afterFrame s) (firstFrame s).length)) :
    Emit (fun s => (List.range (n s)).flatMap (f s)) := by
  simp only [Emit, bitEncode_eq_flatMap, List.flatMap_assoc] at hf ⊢
  exact polyFlatMapRange hn hf

private theorem emitLen {w : Bits → Bits} (hw : IsPolyTime w) : Emit (fun s => (w s).length) := by
  have eq (x : Bits) : firstFrame (delimit x) = x := by simpa using firstFrame_delimit x []
  have h := (hw.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  simp only [Function.comp_def, eq] at h
  exact h

private theorem emitIndex {w : Bits → Bits} (hw : IsPolyTime w) (k : ℕ) :
    Emit (fun s => 5 * (w s).length + k) := by
  have h := emitLen (polyAppend hw (polyAppend hw (polyAppend hw (polyAppend hw
    (polyAppend hw (polyConst (List.replicate k false)))))))
  convert h using 1
  funext s
  simp only [List.length_append, List.length_replicate]
  omega

private theorem poly_self : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode

private theorem var_count {w : Bits → Bits} (hw : IsPolyTime w) :
    IsPolyTime (fun s => List.replicate ((w s).length + 1) false) := by
  simp only [List.replicate_add]
  simpa [Function.comp_def] using polyAppend (hw.comp (polySize Polynomial.X)) (polyConst [false])

private theorem emitRequests : Emit (fun w => (requests (w.length + 1)).map vertices) := by
  simp only [requests, List.map_append, List.map_flatMap]
  apply emitAppend
  · simp only [border, pair, vertices, List.map_cons, List.map_nil, rail, floorAt,
      Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    repeat' first | exact emitConst _ | exact emitIndex poly_self _ | apply emitCons
  · apply emitRange (var_count poly_self)
    simp only [cell, pair, choiceAt, vertices, List.map_cons, List.map_nil, port, lit, rail,
      floorAt, Bool.toNat_false, Bool.toNat_true, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    repeat' first | exact emitConst _ | exact emitIndex polyFirstFrame _ | apply emitCons

private def makeEdge (w : Bits) (j : ℕ) := 0 :: 1 :: (List.range (w.length + 1)).flatMap fun i =>
  if lookup true w j i then [lit i true, port i]
  else if lookup false w j i then [lit i false, port i] else []

private theorem emitClauses : Emit (fun w => (decodeCNF w).map (clauseEdge (w.length + 1))) := by
  have he (w : Bits) : (decodeCNF w).map (clauseEdge (w.length + 1)) =
      (List.range (decodeCNF w).length).flatMap (fun j => [makeEdge w j]) := by
    simp only [← List.map_eq_flatMap]
    apply List.ext_getElem
    · simp
    intro j hj hj'
    have hj₀ : j < (decodeCNF w).length := by simpa using hj
    simp [clauseEdge, literals, makeEdge, lookup_eq _ _ _ _ hj₀]
  simp only [he]
  apply emitRange count_poly
  refine emitCons ?_ (emitConst [])
  unfold makeEdge
  refine emitCons (emitConst 0) (emitCons (emitConst 1) ?_)
  apply emitRange (var_count polyAfterFrame)
  have look (b : Bool) : IsPolyTime (fun s => lookup b (afterFrame (afterFrame s))
      (firstFrame (afterFrame s)).length (firstFrame s).length) := by
    have mat : IsPolyTime (matrix b) := polyScan _ _ _
    exact polyHead (polyFrameAt (emitLen polyFirstFrame)
      (polyFrameAt (emitLen (polyAfterFrame.comp polyFirstFrame))
        ((polyAfterFrame.comp polyAfterFrame).comp mat)))
  have two (b : Bool) :
      Emit (fun s => [lit (firstFrame s).length b, port (firstFrame s).length]) := by
    simp only [lit, Nat.add_assoc]
    exact emitCons (emitIndex polyFirstFrame (6 + b.toNat))
      (emitCons (emitIndex polyFirstFrame 5) (emitConst []))
  unfold Emit
  simp only [apply_ite (bitEncode (α := List ℕ))]
  exact polyIte (look true) (two true) (polyIte (look false) (two false) (polyConst []))

private theorem target_poly : IsPolyTime (fun w : Bits =>
    bitEncode (instanceOf (w.length + 1) (decodeCNF w))) := by
  have hn : Emit (fun w : Bits => 5 * (w.length + 1) + 5) := by
    simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    exact emitIndex poly_self 10
  exact polyPack hn (emitAppend emitRequests emitClauses)

/-- **SAT reduces to PLANAR SUPPORT OF A HYPERGRAPH (PLANAR VENN DIAGRAM).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson and Pollak (1987); Buchin et al. (2011). -/
public theorem satDec_polyManyOneRed_hypergraphPlanarSupport :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hypergraphPlanarSupportDec := by
  apply (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    cook_levin_SAT_np_complete.1).trans
  refine ⟨_, target_poly, fun w => ?_⟩
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, hypergraphPlanarSupportDec, bitDecode_bitEncode,
    decide_eq_true_eq, wf, true_and]
  exact ⟨feasible, sound (Nat.succ_pos _)⟩

end MetaMathlibExt.Complexity.NPComplete.HypergraphPlanarSupport
