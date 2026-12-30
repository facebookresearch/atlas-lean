/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetPlanarMaxDegreeFourDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to CONNECTED DOMINATING SET on planar graphs of maximum degree 4

This module proves `satDec_polyManyOneRed_connectedDominatingSetPlanarMaxDegreeFour`. The
construction and the proof are derived here.

The reduction starts from dense CNF-SAT. For a formula with `m` clauses in `N` variables, the
vertices of the new graph are the lattice points `(x, y)` with `x < 14 N` and `y < 16 (m + 1) + 2`,
where `y` counts rows from the top, and every edge joins two points at distance one. So the graph is
planar and its degrees are at most 4. A digit at every point says which edges are present:

* `5` is a *forced* point. It is joined to the neighbouring forced points and switches.
* `0` and `1` are *switches*. They are joined to the neighbouring forced points.
* `2`, `4`, `6` and `8` are *leaves*. They are joined to one forced point only: the one below them,
  on their left, on their right or above them, as the digits lie on a numeric keypad.

Every forced point has a leaf, so it belongs to every connected dominating set. The bound is the
number of points with the digits `5` and `1`.

The points form tiles with 14 columns, one column of tiles for every variable: a first row of tiles
and one row of tiles for every clause, each with 16 rows of points, and two last rows of points.

* The columns `3` and `10` of the tiles of a variable are its *strands*, for the positive and for
  the negative literal. From row `10` on, every fourth point of a strand is a switch, `0` and `1` in
  turn, and the forced points between two switches are joined only to each other, to leaves and to
  these switches. So a connected dominating set contains one of any two consecutive switches. Within
  the bound, it contains exactly one switch of every `0` and the `1` below it, and with a `1` also
  every `1` above it on the strand.
* In the first row of tiles, an *arch* of forced points joins the tops of the two strands. So the
  set contains the topmost `0` of one of them, and then not its topmost `1`. The topmost switches
  encode an assignment, and every strand with a chosen `1` belongs to a true literal.
* Every row of tiles has a *horizontal piece* of forced points. It crosses every strand at a `0` and
  at the `1` below it, and either one joins the parts on the left and on the right of the strand.
  The tiles of a clause have one more `0` and `1` on every strand, above these. The `0` only touches
  the horizontal piece above. The `1` touches the horizontal piece of the clause, and also the one
  above if its literal occurs in the clause. Nothing else joins two horizontal pieces, so all of
  them are joined exactly when every clause has a true literal.
* The two last rows join the lower ends of the strands to the last horizontal piece.

The tile of a clause that contains the positive but not the negative literal of the variable, with
`#` for forced points and arrows for leaves:

```text
>#>#<#<>#>#<#<
>#v#<#<>#>#v#<
>##0##<>##0##<
>#>#^#<>#^#<#<
>#>#<#<>#>#<#<
>#v#<vvvv>#>#<
>##1######1>#<
>#>#^#<>#^#<#<
vv>#<#<>#>#<vv
##v#<#<>#>#v##
>##0##<>##0##<
>#>#^#<>#^#<#<
>#>#<#<>#>#<#<
>#v#<#<>#>#v#<
>##1##<>##1##<
>#>#^#<>#^#<#<
```
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetPlanarMaxDegreeFour

open ConnectedDominatingSet (ConnectedDominatingSetInstance Graph ConnectedDominatingSetFeasible)
open DominatingSetPartialGrid.Construction (paddedBits getD_paddedBits length_padClause)
open DominatingSetPartialGrid.PadDense (padDense isPolyTime_padDense decodeCNF_clause_length_le
  decodeCNF_nonempty_length)
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding

/-! ### Graphs drawn on the integer lattice -/

-- `q` is the lattice point to the right of `p` or the one below it, where the second coordinate
-- counts rows from the top.
private def Next (p q : ℤ × ℤ) : Prop := q = (p.1 + 1, p.2) ∨ q = (p.1, p.2 + 1)

private def real (p : ℤ × ℤ) : ℝ × ℝ := (p.1, p.2)

private theorem real_injective : Function.Injective real := fun p q h => by
  simpa [real, Prod.ext_iff] using h

-- A point of the segment between two lattice neighbours is one of them, or it determines both of
-- them by rounding its coordinates down and up.
private theorem mem_segment_real {p q : ℤ × ℤ} {z : ℝ × ℝ} (h : Next p q ∨ Next q p)
    (hz : z ∈ SimpleGraph.Segment (real p) (real q)) :
    z ∈ ({real p, real q} : Set (ℝ × ℝ)) ∨
      ({p, q} : Set (ℤ × ℤ)) = {(⌊z.1⌋, ⌊z.2⌋), (⌈z.1⌉, ⌈z.2⌉)} := by
  obtain ⟨t, h₀, h₁, hx, hy⟩ := hz
  rcases h₀.eq_or_lt with rfl | h₀
  · exact Or.inl (Or.inl (Prod.ext (by simpa using hx) (by simpa using hy)))
  rcases h₁.eq_or_lt with rfl | h₁
  · exact Or.inl (Or.inr (Prod.ext (by simpa using hx) (by simpa using hy)))
  have key : ∀ (k : ℤ) (s : ℝ), 0 < s → s < 1 → ⌊k + s⌋ = k ∧ ⌈k + s⌉ = k + 1 := fun k s _ _ =>
    ⟨Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩,
      Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  have h₂ := key p.1 t h₀ h₁
  have h₃ := key p.2 t h₀ h₁
  have h₄ := key q.1 (1 - t) (by linarith) (by linarith)
  have h₅ := key q.2 (1 - t) (by linarith) (by linarith)
  right
  rcases h with (rfl | rfl) | rfl | rfl <;> simp only [real, Int.cast_add, Int.cast_one] at hx hy
  · rw [show z.1 = p.1 + t by linarith, show z.2 = p.2 by linarith]
    simp [h₂]
  · rw [show z.1 = p.1 by linarith, show z.2 = p.2 + t by linarith]
    simp [h₃]
  · rw [show z.1 = q.1 + (1 - t) by linarith, show z.2 = q.2 by linarith, h₄.1, h₄.2]
    simp [Set.pair_comm]
  · rw [show z.1 = q.1 by linarith, show z.2 = q.2 + (1 - t) by linarith, h₅.1, h₅.2]
    simp [Set.pair_comm]

-- A graph whose vertices are distinct lattice points and whose edges join lattice neighbours is
-- planar.
private theorem isPlanar_of_next {V : Type*} {G : SimpleGraph V} {g : V → ℤ × ℤ}
    (hg : Function.Injective g) (h : ∀ ⦃u v⦄, G.Adj u v → Next (g u) (g v) ∨ Next (g v) (g u)) :
    G.IsPlanar := by
  refine Or.inr ⟨fun v => real (g v), real_injective.comp hg,
    fun v w hvw he => hvw.ne (hg (real_injective he)), ?_⟩
  -- A lattice point on an edge is one of its endpoints.
  have key : ∀ {a b : V} {p : ℤ × ℤ}, G.Adj a b →
      real p ∈ SimpleGraph.Segment (real (g a)) (real (g b)) →
      real p ∈ ({real (g a), real (g b)} : Set (ℝ × ℝ)) := by
    intro a b p hab hp
    refine (mem_segment_real (h hab) hp).elim id fun he => ?_
    have hm : p ∈ ({g a, g b} : Set (ℤ × ℤ)) := by rw [he]; simp [real]
    exact hm.imp (congrArg real) (congrArg real)
  have hreal : ∀ {a b : V} {z : ℝ × ℝ}, z ∈ ({real (g a), real (g b)} : Set (ℝ × ℝ)) →
      ∃ p, real p = z := fun hz => hz.elim (fun h => ⟨_, h.symm⟩) fun h => ⟨_, h.symm⟩
  rintro v w x y hvw hxy hne z ⟨hz, hz'⟩
  rcases mem_segment_real (h hvw) hz with he | he
  · obtain ⟨p, rfl⟩ := hreal he
    exact ⟨he, key hxy hz'⟩
  · rcases mem_segment_real (h hxy) hz' with he' | he'
    · obtain ⟨p, rfl⟩ := hreal he'
      exact ⟨key hvw hz, he'⟩
    · refine absurd (hg.image_injective ?_) hne
      rw [Set.image_pair, Set.image_pair, he, he']

/-! ### Drawings given by digits -/

-- Neighbouring points with the digits `r` on the left and `s` on the right are joined.
private def hJoin (r s : ℕ) : Bool :=
  r == 5 && (s == 5 || s < 2 || s == 4) || s == 5 && (r < 2 || r == 6)

-- Neighbouring points with the digits `r` above and `s` below are joined.
private def vJoin (r s : ℕ) : Bool :=
  r == 5 && (s == 5 || s < 2 || s == 8) || s == 5 && (r < 2 || r == 2)

-- The point `q` lies to the right of `p` or below it, and the digits `t` join them.
private def Step (t : ℕ × ℕ → ℕ) (p q : ℕ × ℕ) : Prop :=
  q = (p.1 + 1, p.2) ∧ hJoin (t p) (t q) = true ∨ q = (p.1, p.2 + 1) ∧ vJoin (t p) (t q) = true

private def Joined (t : ℕ × ℕ → ℕ) (p q : ℕ × ℕ) : Prop := Step t p q ∨ Step t q p

private instance instDecidableStep (t : ℕ × ℕ → ℕ) (p q : ℕ × ℕ) : Decidable (Step t p q) := by
  unfold Step
  infer_instance

private instance instDecidableJoined (t : ℕ × ℕ → ℕ) (p q : ℕ × ℕ) : Decidable (Joined t p q) := by
  unfold Joined
  infer_instance

-- The column and the row of the vertex `v`: the points are numbered row by row.
private def pos (W v : ℕ) : ℕ × ℕ := (v % W, v / W)

-- The edges of the drawing with `W` columns, `H` rows and the digits `t`.
private def drawnEdges (W H : ℕ) (t : ℕ × ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range (H * W)).flatMap fun v =>
    (if decide (v % W + 1 < W) && hJoin (t (pos W v)) (t (pos W (v + 1))) then [(v, v + 1)]
      else []) ++
    if decide (v / W + 1 < H) && vJoin (t (pos W v)) (t (pos W (v + W))) then [(v, v + W)] else []

variable {W H : ℕ} {t : ℕ × ℕ → ℕ}

private theorem Step.lt {p q : ℕ × ℕ} (h : Step t p q) : p.1 + p.2 < q.1 + q.2 := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> dsimp only <;> omega

private theorem Joined.symm {p q : ℕ × ℕ} (h : Joined t p q) : Joined t q p := Or.symm h

private theorem pos_eq_iff (hW : 0 < W) {v x y : ℕ} :
    pos W v = (x, y) ↔ v = W * y + x ∧ x < W := by
  rw [pos, Prod.mk.injEq, and_comm, Nat.div_mod_unique hW, Nat.add_comm, eq_comm]

private theorem lt_of_pos (hW : 0 < W) {v : ℕ} (hv : (pos W v).2 < H) : v < H * W :=
  (Nat.div_lt_iff_lt_mul hW).1 hv

private theorem pos_lt (hW : 0 < W) {v : ℕ} (hv : v < H * W) :
    (pos W v).1 < W ∧ (pos W v).2 < H :=
  ⟨Nat.mod_lt _ hW, (Nat.div_lt_iff_lt_mul hW).2 hv⟩

private theorem mem_drawnEdges (hW : 0 < W) {u v : ℕ} : (u, v) ∈ drawnEdges W H t ↔
    u < H * W ∧ v < H * W ∧ Step t (pos W u) (pos W v) := by
  have hu : u = W * (u / W) + u % W ∧ u % W < W := (pos_eq_iff hW).1 rfl
  have h₁ : v = u + 1 ∧ u % W + 1 < W ↔ pos W v = ((pos W u).1 + 1, (pos W u).2) := by
    rw [pos_eq_iff hW]
    simp only [pos]
    omega
  have h₂ : v = u + W ↔ pos W v = ((pos W u).1, (pos W u).2 + 1) := by
    rw [pos_eq_iff hW]
    simp only [pos, Nat.mul_succ]
    omega
  simp only [drawnEdges, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_ite_nil_right,
    List.mem_singleton, Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq, Step, ← h₁, ← h₂]
  constructor
  · rintro ⟨w, hw, ⟨⟨hx, h⟩, rfl, rfl⟩ | ⟨⟨hy, h⟩, rfl, rfl⟩⟩
    · refine ⟨hw, lt_of_pos hW ?_, Or.inl ⟨⟨rfl, hx⟩, h⟩⟩
      rw [h₁.1 ⟨rfl, hx⟩]
      exact (pos_lt hW hw).2
    · refine ⟨hw, lt_of_pos hW ?_, Or.inr ⟨rfl, h⟩⟩
      rwa [h₂.1 rfl]
  · rintro ⟨hu, hv, ⟨⟨rfl, hx⟩, h⟩ | ⟨rfl, h⟩⟩
    · exact ⟨u, hu, Or.inl ⟨⟨hx, h⟩, rfl, rfl⟩⟩
    · refine ⟨u, hu, Or.inr ⟨⟨?_, h⟩, rfl, rfl⟩⟩
      have := (pos_lt hW hv).2
      rwa [h₂.1 rfl] at this

private theorem wellFormed_drawn (hW : 1 < W) (K : ℕ) :
    ConnectedDominatingSet.WellFormed (H * W, drawnEdges W H t, K) := by
  have hW' : 0 < W := by omega
  refine ⟨List.nodup_flatMap.2 ⟨fun v _ => ?_, ?_⟩, ?_⟩
  · split_ifs <;> simp
    omega
  · refine List.nodup_range.imp fun {u v} huv => ?_
    rintro ⟨a, b⟩ hu hv
    simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton, Prod.mk.injEq] at hu hv
    omega
  · rintro ⟨u, v⟩ h
    obtain ⟨hu, hv, h⟩ := (mem_drawnEdges hW').1 h
    refine ⟨hu, hv, fun huv => ?_, fun h' => lt_asymm h.lt ((mem_drawnEdges hW').1 h').2.2.lt⟩
    dsimp only at huv
    exact h.lt.ne (by rw [huv])

-- The vertices as points of the drawing.
private def place (hW : 0 < W) : Fin (H * W) ↪ ℕ × ℕ where
  toFun v := pos W v
  inj' u v huv := by
    have h₁ := (pos_eq_iff hW (v := u)).1 rfl
    have h₂ := (pos_eq_iff hW (v := v)).1 rfl
    simp only [pos, Prod.mk.injEq] at huv
    rw [huv.1, huv.2] at h₁
    exact Fin.ext (h₁.1.trans h₂.1.symm)

private theorem exists_place (hW : 0 < W) {p : ℕ × ℕ} (hp : p.1 < W ∧ p.2 < H) :
    ∃ v : Fin (H * W), place hW v = p := by
  have hv : pos W (W * p.2 + p.1) = p := (pos_eq_iff hW).2 ⟨rfl, hp.1⟩
  exact ⟨⟨W * p.2 + p.1, lt_of_pos hW (by rw [hv]; exact hp.2)⟩, hv⟩

private theorem adj_drawn (hW : 0 < W) {K : ℕ} {u v : Fin (H * W)} :
    (Graph (H * W, drawnEdges W H t, K)).Adj u v ↔ Joined t (place hW u) (place hW v) := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, mem_drawnEdges hW,
    mem_drawnEdges hW]
  refine ⟨fun h => h.2.imp (fun h => h.2.2) fun h => h.2.2,
    fun h => ⟨?_, h.imp (fun h => ⟨u.2, v.2, h⟩) fun h => ⟨v.2, u.2, h⟩⟩⟩
  rintro rfl
  exact h.elim (fun h => h.lt.false) fun h => h.lt.false

private theorem isPlanar_drawn (hW : 0 < W) (K : ℕ) :
    (Graph (H * W, drawnEdges W H t, K)).IsPlanar := by
  refine isPlanar_of_next (g := fun v => (((place hW v).1 : ℤ), ((place hW v).2 : ℤ)))
    (fun u v huv => (place hW).injective ?_) fun u v huv => ?_
  · rw [Prod.mk.injEq] at huv
    exact Prod.ext (by exact_mod_cast huv.1) (by exact_mod_cast huv.2)
  · have key : ∀ {p q : ℕ × ℕ}, Step t p q → Next (p.1, p.2) (q.1, q.2) := by
      rintro p q (⟨rfl, -⟩ | ⟨rfl, -⟩)
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
    exact ((adj_drawn hW).1 huv).imp key key

private theorem degree_drawn_le (hW : 0 < W) {K : ℕ} (v : Fin (H * W))
    [Fintype ((Graph (H * W, drawnEdges W H t, K)).neighborSet v)] :
    (Graph (H * W, drawnEdges W H t, K)).degree v ≤ 4 := by
  let p := place hW v
  refine (Finset.card_le_card_of_injOn (t := {(p.1 + 1, p.2), (p.1, p.2 + 1), (p.1 - 1, p.2),
    (p.1, p.2 - 1)}) (place hW) (fun u hu => ?_) (place hW).injective.injOn).trans
      Finset.card_le_four
  rcases (adj_drawn hW).1 ((SimpleGraph.mem_neighborFinset _ _ _).1 hu) with
    (⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩ | ⟨h, -⟩ <;> simp [p, h]

/-! ### Connected dominating sets of drawings -/

-- An induced subgraph on a nonempty set is connected when every property that spreads along its
-- edges holds for all of its vertices or for none.
private theorem connected_induce_iff {V : Type*} {G : SimpleGraph V} {S : Set V} :
    (G.induce S).Connected ↔ S.Nonempty ∧ ∀ C : V → Prop,
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → C u → C v) → ∀ u ∈ S, ∀ v ∈ S, C u → C v := by
  constructor
  · intro hG
    refine ⟨Set.nonempty_coe_sort.1 hG.nonempty, fun C hC u hu v hv => ?_⟩
    have key : ∀ a b : S, Relation.ReflTransGen (G.induce S).Adj a b → C a → C b := by
      intro a b hab
      induction hab with
      | refl => exact id
      | tail _ hbc ih => exact fun h => hC _ (Subtype.coe_prop _) _ (Subtype.coe_prop _) hbc (ih h)
    exact key ⟨u, hu⟩ ⟨v, hv⟩ ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (hG.preconnected _ _))
  · rintro ⟨⟨a, ha⟩, h⟩
    have : Nonempty S := ⟨⟨a, ha⟩⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨hv, huv⟩ := h (fun w => ∃ hw : w ∈ S, (G.induce S).Reachable u ⟨w, hw⟩)
      (fun w _ x hx hwx ⟨hw, hr⟩ => ⟨hx, hr.trans (SimpleGraph.Adj.reachable hwx)⟩)
      u u.2 v v.2 ⟨u.2, .refl _⟩
    exact huv

-- The set `T` of points is a connected dominating set with at most `K` elements of the drawing with
-- `W` columns, `H` rows and the digits `t`.
private structure Solves (W H : ℕ) (t : ℕ × ℕ → ℕ) (K : ℕ) (T : Finset (ℕ × ℕ)) : Prop where
  card_le : T.card ≤ K
  lt : ∀ p ∈ T, p.1 < W ∧ p.2 < H
  dom : ∀ p : ℕ × ℕ, p.1 < W → p.2 < H → p ∈ T ∨ ∃ q ∈ T, Joined t q p
  conn : ∀ C : ℕ × ℕ → Prop, (∀ p ∈ T, ∀ q ∈ T, Joined t p q → C p → C q) →
    ∀ p ∈ T, ∀ q ∈ T, C p → C q

private theorem feasible_drawn_iff (hW : 0 < W) (hH : 0 < H) {K : ℕ} :
    ConnectedDominatingSetFeasible (H * W, drawnEdges W H t, K) ↔ ∃ T, Solves W H t K T := by
  constructor
  · rintro ⟨S, hK, hdom, hconn⟩
    have hmem := fun v => Finset.mem_map' (a := v) (s := S) (place hW)
    refine ⟨S.map (place hW), by rwa [Finset.card_map], fun p hp => ?_, fun p h₁ h₂ => ?_,
      fun C hC p hp q hq => ?_⟩
    · obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hp
      exact pos_lt hW v.2
    · obtain ⟨v, rfl⟩ := exists_place hW ⟨h₁, h₂⟩
      exact (hdom v).imp (hmem v).2 fun ⟨u, hu, huv⟩ => ⟨_, (hmem u).2 hu, (adj_drawn hW).1 huv⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hq
      exact (connected_induce_iff.1 hconn).2 (fun v => C (place hW v)) (fun u hu v hv huv =>
        hC _ ((hmem u).2 hu) _ ((hmem v).2 hv) ((adj_drawn hW).1 huv)) u hu v hv
  · rintro ⟨T, hT⟩
    refine ⟨T.preimage (place hW) (place hW).injective.injOn, ?_, fun v => ?_,
      connected_induce_iff.2 ⟨?_, fun C hC u hu v hv hCu => ?_⟩⟩
    · exact (Finset.card_le_card_of_injOn (place hW) (fun v hv => by simpa using hv)
        (place hW).injective.injOn).trans hT.card_le
    · have hv := pos_lt hW v.2
      refine (hT.dom _ hv.1 hv.2).imp Finset.mem_preimage.2 fun ⟨q, hq, hqv⟩ => ?_
      obtain ⟨u, rfl⟩ := exists_place hW (hT.lt q hq)
      exact ⟨u, Finset.mem_preimage.2 hq, (adj_drawn hW).2 hqv⟩
    · obtain ⟨q, hq⟩ : ∃ q, q ∈ T :=
        (hT.dom (0, 0) hW hH).elim (fun h => ⟨_, h⟩) fun ⟨q, hq, _⟩ => ⟨q, hq⟩
      obtain ⟨u, rfl⟩ := exists_place hW (hT.lt q hq)
      exact ⟨u, by simpa using hq⟩
    · simp only [Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe] at hC hu hv
      obtain ⟨w, hw, hCw⟩ := hT.conn (fun p => ∃ w : Fin (H * W), place hW w = p ∧ C w)
        (fun p hp q hq hpq ⟨w, hw, hCw⟩ => by
          obtain ⟨x, rfl⟩ := exists_place hW (hT.lt q hq)
          subst hw
          exact ⟨x, rfl, hC w hp x hq ((adj_drawn hW).2 hpq) hCw⟩) _ hu _ hv ⟨u, rfl, hCu⟩
      exact (place hW).injective hw ▸ hCw

/-! ### The picture -/

-- The digits of a tile in the first row of tiles.
private def topRows : List ℕ :=
  [65655555555454,
   65658888885454,
   65655546555454,
   65658546585454,
   65654546565454,
   65254222265254,
   65554555565554,
   65654546565454,
   22654546565422,
   55254546565255,
   65505546550554,
   65658546585454,
   65654546565454,
   65254546565254,
   65515546551554,
   65658546585454]

-- The digits of a tile in the row of tiles of a clause. The digits `3` and `7` depend on the
-- literal of the strand next to them: they stand for `5` and `2` if it occurs in the clause, and
-- otherwise for a leaf that points away from the strand.
private def clauseRows : List ℕ :=
  [65654546565454,
   65254546565254,
   65505546550554,
   65658546585454,
   65654546565454,
   65754222265754,
   65315555551354,
   65658546585454,
   22654546565422,
   55254546565255,
   65505546550554,
   65658546585454,
   65654546565454,
   65254546565254,
   65515546551554,
   65658546585454]

-- The digits of the last two rows, below the tiles of the last clause.
private def endRows : List ℕ :=
  [65554546565554,
   65886546548854]

-- The digit in column `p.1` of row `p.2`, or `9` below the last row.
private def digit (rows : List ℕ) (p : ℕ × ℕ) : ℕ :=
  rows.getD p.2 99999999999999 / 10 ^ (13 - p.1) % 10

-- The digits of a tile in the first row (`k = 0`), in the row of a clause (`k = 1`) and in the last
-- rows (`k = 2`). In the row of a clause, `l` and `r` say whether the literals of the left and of
-- the right strand occur in the clause.
private def tile (k : ℕ) (l r : Bool) (p : ℕ × ℕ) : ℕ :=
  let c := digit (if k = 0 then topRows else if k = 1 then clauseRows else endRows) p
  if c = 3 ∨ c = 7 then
    if k = 1 ∧ (if p.1 < 7 then l else r) = true then if c = 3 then 5 else 2
    else if p.1 < 7 then 4 else 6
  else c

-- Which of the three cases applies to the tiles in row `i` when there are `m` clauses.
private def kind (m i : ℕ) : ℕ := if i = 0 then 0 else if i ≤ m then 1 else 2

-- The tile in row `i` and column `j`: `β i j b` says whether the clause of this row contains the
-- literal of the variable `j` that is true for the value `b`.
private def tileAt (m : ℕ) (β : ℕ → ℕ → Bool → Bool) (i j : ℕ) : ℕ × ℕ → ℕ :=
  tile (kind m i) (β i j true) (β i j false)

-- The digit at a point of the whole picture.
private def cell (m : ℕ) (β : ℕ → ℕ → Bool → Bool) (p : ℕ × ℕ) : ℕ :=
  tileAt m β (p.2 / 16) (p.1 / 14) (p.1 % 14, p.2 % 16)

-- The points of a tile, and the point `p` of the tile in row `i` and column `j` as a point of the
-- whole picture.
private def cells : List (ℕ × ℕ) := List.range 14 ×ˢ List.range 16

private def pt (i j : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (14 * j + p.1, 16 * i + p.2)

variable {m : ℕ} {β : ℕ → ℕ → Bool → Bool}

private theorem mem_cells {p : ℕ × ℕ} : p ∈ cells ↔ p.1 < 14 ∧ p.2 < 16 := by
  rw [cells, List.mem_product, List.mem_range, List.mem_range]

private theorem exists_pt (p : ℕ × ℕ) : ∃ i j, ∃ q ∈ cells, p = pt i j q :=
  ⟨p.2 / 16, p.1 / 14, (p.1 % 14, p.2 % 16),
    mem_cells.2 ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩,
    Prod.ext (Nat.div_add_mod _ _).symm (Nat.div_add_mod _ _).symm⟩

private theorem pt_div_mod (i j : ℕ) {p : ℕ × ℕ} (hp : p ∈ cells) :
    (pt i j p).1 / 14 = j ∧ (pt i j p).1 % 14 = p.1 ∧ (pt i j p).2 / 16 = i ∧
      (pt i j p).2 % 16 = p.2 := by
  rw [mem_cells] at hp
  simp only [pt]
  omega

private theorem cell_pt (i j : ℕ) {p : ℕ × ℕ} (hp : p ∈ cells) :
    cell m β (pt i j p) = tileAt m β i j p := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := pt_div_mod i j hp
  rw [cell, e₁, e₂, e₃, e₄]

private theorem kind_eq {i : ℕ} (hi : i ≤ m + 1) :
    i = 0 ∧ kind m i = 0 ∨ 0 < i ∧ i ≤ m ∧ kind m i = 1 ∨ i = m + 1 ∧ kind m i = 2 := by
  unfold kind
  split_ifs <;> omega

private theorem kind_succ {i : ℕ} (hi : i < m) : kind m (i + 1) = 1 := by
  simp [kind, hi]

-- Two points of a tile are joined in the picture when they are joined in the tile.
private theorem step_pt (i j : ℕ) {p q : ℕ × ℕ} (hp : p ∈ cells) (hq : q ∈ cells) :
    Step (cell m β) (pt i j p) (pt i j q) ↔ Step (tileAt m β i j) p q := by
  have h₁ : pt i j q = ((pt i j p).1 + 1, (pt i j p).2) ↔ q = (p.1 + 1, p.2) := by
    simp only [pt, Prod.ext_iff]
    omega
  have h₂ : pt i j q = ((pt i j p).1, (pt i j p).2 + 1) ↔ q = (p.1, p.2 + 1) := by
    simp only [pt, Prod.ext_iff]
    omega
  rw [Step, Step, h₁, h₂, cell_pt i j hp, cell_pt i j hq]

private theorem joined_pt (i j : ℕ) {p q : ℕ × ℕ} (hp : p ∈ cells) (hq : q ∈ cells) :
    Joined (cell m β) (pt i j p) (pt i j q) ↔ Joined (tileAt m β i j) p q :=
  or_congr (step_pt i j hp hq) (step_pt i j hq hp)

-- What holds for these six tiles holds for all tiles of the picture, because only the tiles of a
-- clause depend on the literals.
private def tiles : List (ℕ × Bool × Bool) :=
  [(0, false, false), (1, false, false), (1, false, true), (1, true, false), (1, true, true),
    (2, false, false)]

private theorem tileAt_check {Q : ℕ → (ℕ × ℕ → ℕ) → Prop} (i j : ℕ)
    (h : ∀ x ∈ tiles, Q x.1 (tile x.1 x.2.1 x.2.2)) : Q (kind m i) (tileAt m β i j) := by
  have h' : ∀ k l r, k ≠ 1 → tile k l r = tile k false false := fun k l r hk => by
    funext p
    simp [tile, hk]
  unfold tileAt kind
  split_ifs
  · rw [h' _ _ _ (by decide)]
    exact h (0, false, false) (by decide)
  · exact h (1, _, _) (by cases β i j true <;> cases β i j false <;> decide)
  · rw [h' _ _ _ (by decide)]
    exact h (2, false, false) (by decide)

-- The points of the picture for `N` variables.
private def points (N m : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (14 * N) ×ˢ Finset.range (16 * (m + 1) + 2)

variable {N : ℕ}

private theorem mem_points {p : ℕ × ℕ} :
    p ∈ points N m ↔ p.1 < 14 * N ∧ p.2 < 16 * (m + 1) + 2 := by
  simp [points]

private theorem mem_points_pt {i j : ℕ} {p : ℕ × ℕ} (hp : p ∈ cells) :
    pt i j p ∈ points N m ↔ i ≤ m + 1 ∧ j < N ∧ (kind m i = 2 → p.2 < 2) := by
  rw [mem_points]
  rw [mem_cells] at hp
  simp only [pt]
  unfold kind
  split_ifs <;> simp <;> omega

-- The points with the digits `5` and `1`. Their number is the bound of the instance.
private def core (N m : ℕ) (β : ℕ → ℕ → Bool → Bool) : Finset (ℕ × ℕ) :=
  (points N m).filter fun p => cell m β p = 5 ∨ cell m β p = 1

-- The column of the strand of the literal that is true for the value `b` of the variable, and the
-- column of forced points next to it at the border of the tile.
private def strand (b : Bool) : ℕ := if b then 3 else 10

private def side (b : Bool) : ℕ := if b then 1 else 12

-- The points next to `p`.
private def around (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  [(p.1 + 1, p.2), (p.1, p.2 + 1), (p.1 - 1, p.2), (p.1, p.2 - 1)]

/-! ### From an assignment to a connected dominating set -/

-- If the variable has the value `u`, then the point with the digit `c` in column `a` of a tile is
-- chosen when it is a forced point, a switch `1` of the true literal or a switch `0` of the false
-- literal.
private def on (u : Bool) (a c : ℕ) : Bool := c == 5 || c == if u == decide (a < 7) then 1 else 0

-- The points that the assignment `α` chooses.
private def chosen (N m : ℕ) (β : ℕ → ℕ → Bool → Bool) (α : ℕ → Bool) : Finset (ℕ × ℕ) :=
  (points N m).filter fun p => on (α (p.1 / 14)) (p.1 % 14) (cell m β p) = true

-- The chosen points of the tile `t`.
private def onTile (t : ℕ × ℕ → ℕ) (u : Bool) (p : ℕ × ℕ) : Bool :=
  decide (p.1 < 14) && decide (p.2 < 16) && on u p.1 (t p)

-- A set of points of a tile as a number whose binary digits are its indicator function.
private def num (p : ℕ × ℕ) : ℕ := 14 * p.2 + p.1

private def mask (l : List (ℕ × ℕ)) : ℕ := l.foldr (2 ^ num · ||| ·) 0

-- A search in the graph with the neighbour lists `next`: the points that can be reached from the
-- points of `todo`, together with the points of the set `done` found before, in at most `n` rounds.
private def search (next : ℕ × ℕ → List (ℕ × ℕ)) : ℕ → ℕ → List (ℕ × ℕ) → ℕ
  | 0, done, _ => done
  | _ + 1, done, [] => done
  | n + 1, done, p :: todo =>
    let new := (next p).filter fun q => !done.testBit (num q)
    search next n (mask new ||| done) (new ++ todo)

private def nexts (t : ℕ × ℕ → ℕ) (u : Bool) (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  (around p).filter fun q => onTile t u q && decide (Joined t p q)

-- Every point of `L` is joined to a point of `s` through chosen points of the tile `t`.
private def Reaches (t : ℕ × ℕ → ℕ) (u : Bool) (s L : List (ℕ × ℕ)) : Prop :=
  (s.all (onTile t u) && L.all fun p =>
    decide (p.1 < 14) && (search (nexts t u) 224 (mask s) s).testBit (num p)) = true

private instance instDecidableReaches (t : ℕ × ℕ → ℕ) (u : Bool) (s L : List (ℕ × ℕ)) :
    Decidable (Reaches t u s L) := by
  unfold Reaches
  infer_instance

private theorem testBit_mask {l : List (ℕ × ℕ)} {i : ℕ} :
    (mask l).testBit i = true ↔ ∃ p ∈ l, num p = i := by
  unfold mask
  induction l with
  | nil => simp
  | cons p l ih => simp [ih, Nat.testBit_two_pow]

private theorem search_induction {next : ℕ × ℕ → List (ℕ × ℕ)} {Q : ℕ × ℕ → Prop}
    (hQ : ∀ p, Q p → ∀ q ∈ next p, Q q) (n done : ℕ) (todo : List (ℕ × ℕ))
    (h₁ : ∀ i, done.testBit i = true → ∃ p, Q p ∧ num p = i) (h₂ : ∀ p ∈ todo, Q p) :
    ∀ i, (search next n done todo).testBit i = true → ∃ p, Q p ∧ num p = i := by
  induction n generalizing done todo with
  | zero => exact h₁
  | succ n ih =>
    cases todo with
    | nil => exact h₁
    | cons p todo =>
      have hnew : ∀ q ∈ (next p).filter fun q => !done.testBit (num q), Q q := fun q hq =>
        hQ p (h₂ p List.mem_cons_self) q (List.mem_filter.1 hq).1
      refine ih _ _ (fun i hi => ?_) fun q hq => ?_
      · rw [Nat.testBit_or, Bool.or_eq_true, testBit_mask] at hi
        exact hi.elim (fun ⟨q, hq, he⟩ => ⟨q, hnew q hq, he⟩) (h₁ i)
      · exact (List.mem_append.1 hq).elim (hnew q) fun hq => h₂ q (List.mem_cons_of_mem _ hq)

-- The columns in which a tile is joined to the tile below it.
private def walls : List ℕ := [1, 3, 5, 8, 10, 12]

section Tiles

variable (β) {i : ℕ} (j : ℕ) (u : Bool)

-- In every tile, the point `(1, 15)` of the horizontal piece is joined to the left and to the right
-- border, in row `9`, and to the lower border, except for the strand of the false literal.
private theorem reaches_base (hi : i ≤ m) : Reaches (tileAt m β i j) u [(1, 15)]
    [(0, 9), (13, 9), (5, 15), (8, 15), (12, 15), (strand u, 15)] := by
  have := kind_eq (m := m) (i := i) (by omega)
  exact tileAt_check (Q := fun k t => ∀ u, k ≠ 2 → Reaches t u [(1, 15)]
    [(0, 9), (13, 9), (5, 15), (8, 15), (12, 15), (strand u, 15)]) i j (by decide +kernel) u
      (by omega)

-- A true literal of the clause joins it to the upper border.
private theorem reaches_up (hi : i < m) (h : β (i + 1) j u = true) :
    Reaches (tileAt m β (i + 1) j) u [(1, 15)] [(side u, 0)] := by
  have key : ∀ u l r : Bool, (if u then l else r) = true →
      Reaches (tile 1 l r) u [(1, 15)] [(side u, 0)] := by
    decide +kernel
  rw [tileAt, kind_succ hi]
  exact key u _ _ (by cases u <;> exact h)

-- Below the upper border, the strand of the false literal is joined to the column next to it.
private theorem reaches_down (hi : i ≤ m) :
    Reaches (tileAt m β (i + 1) j) u [(side !u, 0)] [(strand !u, 0)] := by
  have := kind_eq (m := m) (i := i + 1) (by omega)
  exact tileAt_check (Q := fun k t => ∀ u, k ≠ 0 → Reaches t u [(side !u, 0)] [(strand !u, 0)])
    (i + 1) j (by decide +kernel) u (by omega)

-- All chosen points of a tile are joined to its upper or lower border.
private theorem reaches_all (i : ℕ) : Reaches (tileAt m β i j) u
    ((if kind m i = 0 then [] else walls.map (·, 0)) ++
      if kind m i = 2 then [] else walls.map (·, 15)) (cells.filter (onTile (tileAt m β i j) u)) :=
  tileAt_check (Q := fun k t => ∀ u, Reaches t u ((if k = 0 then [] else walls.map (·, 0)) ++
    if k = 2 then [] else walls.map (·, 15)) (cells.filter (onTile t u))) i j (by decide +kernel) u

-- Neighbouring tiles touch at forced points.
private theorem tileAt_wall {a : ℕ} (hi : i ≤ m) (ha : a ∈ walls) :
    tileAt m β i j (a, 15) = 5 ∧ tileAt m β (i + 1) j (a, 0) = 5 := by
  have h₁ := kind_eq (m := m) (i := i) (by omega)
  have h₂ := kind_eq (m := m) (i := i + 1) (by omega)
  have key := fun i => tileAt_check (m := m) (β := β) (Q := fun k t => ∀ a ∈ walls,
    (k ≠ 2 → t (a, 15) = 5) ∧ (k ≠ 0 → t (a, 0) = 5)) i j (by decide +kernel) a ha
  exact ⟨(key i).1 (by omega), (key (i + 1)).2 (by omega)⟩

private theorem tileAt_link (hi : i ≤ m) :
    tileAt m β i j (13, 9) = 5 ∧ tileAt m β i (j + 1) (0, 9) = 5 := by
  have := kind_eq (m := m) (i := i) (by omega)
  have key := fun j => tileAt_check (m := m) (β := β) (Q := fun k t => k ≠ 2 → t (13, 9) = 5 ∧
    t (0, 9) = 5) i j (by decide +kernel) (by omega)
  exact ⟨(key j).1, (key (j + 1)).2⟩

private theorem snd_lt_of_on (hi : i = m + 1) {p : ℕ × ℕ} (hp : p ∈ cells)
    (h : on u p.1 (tileAt m β i j p) = true) : p.2 < 2 := by
  have := kind_eq hi.le
  exact tileAt_check (Q := fun k t => ∀ p ∈ cells, ∀ u, k = 2 → on u p.1 (t p) = true → p.2 < 2)
    i j (by decide +kernel) p hp u (by omega) h

end Tiles

variable {α : ℕ → Bool}

private theorem mem_chosen_pt {i j : ℕ} {p : ℕ × ℕ} (hp : p ∈ cells) :
    pt i j p ∈ chosen N m β α ↔ (i ≤ m + 1 ∧ j < N) ∧ on (α j) p.1 (tileAt m β i j p) = true := by
  obtain ⟨e₁, e₂, -⟩ := pt_div_mod i j hp
  rw [chosen, Finset.mem_filter, mem_points, cell_pt i j hp, e₁, e₂]
  refine and_congr_left fun hon => ?_
  have h₃ : i = m + 1 → p.2 < 2 := fun hi => snd_lt_of_on β j _ hi hp hon
  rw [mem_cells] at hp
  simp only [pt]
  omega

private theorem mem_chosen_of_five {i j : ℕ} {p : ℕ × ℕ} (hp : p ∈ cells) (hi : i ≤ m + 1)
    (hj : j < N) (h : tileAt m β i j p = 5) : pt i j p ∈ chosen N m β α :=
  (mem_chosen_pt hp).2 ⟨⟨hi, hj⟩, by rw [h]; rfl⟩

-- The property `C` spreads along the edges between chosen points.
private def Spreads (N m : ℕ) (β : ℕ → ℕ → Bool → Bool) (α : ℕ → Bool) (C : ℕ × ℕ → Prop) : Prop :=
  ∀ p ∈ chosen N m β α, ∀ q ∈ chosen N m β α, Joined (cell m β) p q → C p → C q

variable {C : ℕ × ℕ → Prop}

-- If `C` has the truth value `D` at the points of `s`, then also at the points of `L`.
private theorem Spreads.reaches (hC : Spreads N m β α C) {i j : ℕ} (hi : i ≤ m + 1) (hj : j < N)
    {s L : List (ℕ × ℕ)} (h : Reaches (tileAt m β i j) (α j) s L) {D : Prop}
    (hs : ∀ p ∈ s, C (pt i j p) ↔ D) : ∀ p ∈ L, C (pt i j p) ↔ D := by
  have hon : ∀ {p}, onTile (tileAt m β i j) (α j) p = true →
      p ∈ cells ∧ pt i j p ∈ chosen N m β α := fun {p} hp => by
    simp only [onTile, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hc := mem_cells.2 hp.1
    exact ⟨hc, (mem_chosen_pt hc).2 ⟨⟨hi, hj⟩, hp.2⟩⟩
  simp only [Reaches, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hs' : ∀ p ∈ s, onTile (tileAt m β i j) (α j) p = true ∧ (C (pt i j p) ↔ D) := fun p hp =>
    ⟨h.1 p hp, hs p hp⟩
  intro p hp
  obtain ⟨hp, hbit⟩ := h.2 p hp
  obtain ⟨q, ⟨hq, hqD⟩, hqp⟩ := search_induction
    (Q := fun p => onTile (tileAt m β i j) (α j) p = true ∧ (C (pt i j p) ↔ D)) (by
      rintro p ⟨hp, hD⟩ q hq
      have hq := (List.mem_filter.1 hq).2
      rw [Bool.and_eq_true, decide_eq_true_eq] at hq
      obtain ⟨hp, hp'⟩ := hon hp
      obtain ⟨hq', hq''⟩ := hon hq.1
      have hpq := (joined_pt i j hp hq').2 hq.2
      exact ⟨hq.1, Iff.trans ⟨hC _ hq'' _ hp' hpq.symm, hC _ hp' _ hq'' hpq⟩ hD⟩) _ _ _
    (fun i hi => (testBit_mask.1 hi).imp fun p hp => ⟨hs' p hp.1, hp.2⟩) hs' _ hbit
  obtain rfl : q = p := by
    have hq := mem_cells.1 (hon hq).1
    simp only [num] at hqp
    exact Prod.ext (by omega) (by omega)
  exact hqD

-- Neighbouring tiles are joined.
private theorem Spreads.next (hC : Spreads N m β α C) {i j i' j' : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ cells ∧ i ≤ m + 1 ∧ j < N) (hq : q ∈ cells ∧ i' ≤ m + 1 ∧ j' < N)
    (h : tileAt m β i j p = 5 ∧ tileAt m β i' j' q = 5)
    (hpq : pt i' j' q = ((pt i j p).1 + 1, (pt i j p).2) ∨
      pt i' j' q = ((pt i j p).1, (pt i j p).2 + 1)) : C (pt i j p) ↔ C (pt i' j' q) := by
  have hjoin : Joined (cell m β) (pt i j p) (pt i' j' q) := by
    refine Or.inl (hpq.imp (fun hpq => ⟨hpq, ?_⟩) fun hpq => ⟨hpq, ?_⟩) <;>
      rw [cell_pt i j hp.1, cell_pt i' j' hq.1, h.1, h.2] <;> rfl
  have hp := mem_chosen_of_five (α := α) hp.1 hp.2.1 hp.2.2 h.1
  have hq := mem_chosen_of_five (α := α) hq.1 hq.2.1 hq.2.2 h.2
  exact ⟨hC _ hp _ hq hjoin, hC _ hq _ hp hjoin.symm⟩

private theorem Spreads.down (hC : Spreads N m β α C) {i j a : ℕ} (hi : i ≤ m) (hj : j < N)
    (ha : a ∈ walls) : C (pt i j (a, 15)) ↔ C (pt (i + 1) j (a, 0)) := by
  have hc : ∀ a ∈ walls, (a, 15) ∈ cells ∧ (a, 0) ∈ cells := by decide
  exact hC.next ⟨(hc a ha).1, by omega, hj⟩ ⟨(hc a ha).2, by omega, hj⟩ (tileAt_wall β j hi ha)
    (Or.inr (by simp [pt]; omega))

private theorem Spreads.right (hC : Spreads N m β α C) {i j : ℕ} (hi : i ≤ m) (hj : j + 1 < N) :
    C (pt i j (13, 9)) ↔ C (pt i (j + 1) (0, 9)) :=
  hC.next ⟨by decide, by omega, by omega⟩ ⟨by decide, by omega, hj⟩ (tileAt_link β j hi)
    (Or.inl (by simp [pt]; omega))

private theorem Spreads.base (hC : Spreads N m β α C) {i j : ℕ} (hi : i ≤ m) (hj : j < N) :
    ∀ p ∈ [(0, 9), (13, 9), (5, 15), (8, 15), (12, 15), (strand (α j), 15)],
      C (pt i j p) ↔ C (pt i j (1, 15)) :=
  hC.reaches (by omega) hj (reaches_base β j (α j) hi) (by simp)

private theorem Spreads.side (hC : Spreads N m β α C) {i j : ℕ} (hi : i ≤ m) (hj : j < N)
    (b : Bool) : C (pt i j (side b, 15)) ↔ C (pt i j (1, 15)) := by
  cases b
  · exact hC.base hi hj (12, 15) (by simp)
  · rfl

-- All tiles of a row are joined.
private theorem Spreads.row (hC : Spreads N m β α C) {i j : ℕ} (hi : i ≤ m) (hj : j < N) :
    C (pt i j (1, 15)) ↔ C (pt i 0 (1, 15)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih (by omega), ← hC.base hi hj (0, 9) (by simp), ← hC.right hi hj]
    exact hC.base hi (by omega) _ (by simp)

-- If every clause has a true literal, then all rows of tiles are joined.
private theorem Spreads.rows (hC : Spreads N m β α C)
    (hβ : ∀ i < m, ∃ j < N, β (i + 1) j (α j) = true) {i j : ℕ} (hi : i ≤ m) (hj : j < N) :
    C (pt i j (1, 15)) ↔ C (pt 0 0 (1, 15)) := by
  induction i generalizing j with
  | zero => exact hC.row hi hj
  | succ i ih =>
    obtain ⟨j', hj', hβ⟩ := hβ i hi
    rw [hC.row hi hj, ← hC.row hi hj', ← ih (by omega) hj',
      ← hC.reaches (by omega) hj' (reaches_up β j' (α j') hi hβ) (D := C (pt (i + 1) j' (1, 15)))
        (by simp) _ (List.mem_singleton_self _), ← hC.side (by omega) hj' (α j')]
    exact (hC.down (by omega) hj' (by cases α j' <;> decide)).symm

private theorem Spreads.wall (hC : Spreads N m β α C) {i j a : ℕ} (hi : i ≤ m) (hj : j < N)
    (ha : a ∈ walls) : C (pt i j (a, 15)) ↔ C (pt i j (1, 15)) := by
  have hb := hC.base hi hj
  have h₁ : C (pt i j (strand (α j), 15)) ↔ C (pt i j (1, 15)) := hb _ (by simp)
  have h₂ : C (pt i j (strand !α j, 15)) ↔ C (pt i j (1, 15)) := by
    rw [hC.down hi hj (by cases α j <;> decide), ← hC.side hi hj (!α j),
      hC.down hi hj (by cases α j <;> decide)]
    exact hC.reaches (by omega) hj (reaches_down β j (α j) hi) (by simp) _
      (List.mem_singleton_self _)
  simp only [walls, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · cases hα : α j <;> rw [hα] at h₁ h₂ <;> assumption
  · exact hb _ (by simp)
  · exact hb _ (by simp)
  · cases hα : α j <;> rw [hα] at h₁ h₂ <;> assumption
  · exact hb _ (by simp)

-- If every clause has a true literal, then all chosen points are joined.
private theorem Spreads.iff (hC : Spreads N m β α C)
    (hβ : ∀ i < m, ∃ j < N, β (i + 1) j (α j) = true) {p : ℕ × ℕ} (hp : p ∈ chosen N m β α) :
    C p ↔ C (pt 0 0 (1, 15)) := by
  obtain ⟨i, j, q, hq, rfl⟩ := exists_pt p
  obtain ⟨⟨hi, hj⟩, hon⟩ := (mem_chosen_pt hq).1 hp
  have hk := kind_eq hi
  refine hC.reaches hi hj (reaches_all β j (α j) i) (fun p hp => ?_) q
    (List.mem_filter.2 ⟨hq, by simpa [onTile, hon] using mem_cells.1 hq⟩)
  obtain ⟨a, ha, ⟨rfl, hk'⟩ | ⟨rfl, hk'⟩⟩ : ∃ a ∈ walls,
      p = (a, 0) ∧ kind m i ≠ 0 ∨ p = (a, 15) ∧ kind m i ≠ 2 := by
    revert p
    rcases hk with ⟨-, hk⟩ | ⟨-, -, hk⟩ | ⟨-, hk⟩ <;> rw [hk] <;> decide
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [← hC.down (by omega) hj ha, hC.wall (by omega) hj ha, hC.rows hβ (by omega) hj]
  · rw [hC.wall (by omega) hj ha, hC.rows hβ (by omega) hj]

-- The number of chosen points does not exceed the bound: a chosen switch `0` lies four rows above a
-- switch `1` that is not chosen.
private theorem card_chosen_le : (chosen N m β α).card ≤ (core N m β).card := by
  have hoff : ∀ p ∈ chosen N m β α, cell m β p = 0 → (p.1, p.2 + 4) ∈ core N m β ∧
      (p.1, p.2 + 4) ∉ chosen N m β α := by
    intro p hp h₀
    obtain ⟨i, j, q, hq, rfl⟩ := exists_pt p
    obtain ⟨⟨hi, hj⟩, hon⟩ := (mem_chosen_pt hq).1 hp
    rw [cell_pt i j hq] at h₀
    rw [h₀] at hon
    obtain ⟨hk, hq₁, hq₂, h₁⟩ := tileAt_check (Q := fun k t => ∀ p ∈ cells, t p = 0 →
      k ≠ 2 ∧ p.1 < 14 ∧ p.2 + 4 < 16 ∧ t (p.1, p.2 + 4) = 1) i j (by decide +kernel) q hq h₀
    have hq' : (q.1, q.2 + 4) ∈ cells := mem_cells.2 ⟨hq₁, hq₂⟩
    rw [show ((pt i j q).1, (pt i j q).2 + 4) = pt i j (q.1, q.2 + 4) from rfl, core,
      Finset.mem_filter, cell_pt i j hq', mem_chosen_pt hq', h₁, mem_points_pt hq']
    refine ⟨⟨⟨hi, hj, fun h => absurd h hk⟩, Or.inr rfl⟩, fun h => ?_⟩
    have h := h.2
    unfold on at hon h
    split_ifs at hon h <;> simp_all
  refine Finset.card_le_card_of_injOn (fun p => if cell m β p = 0 then (p.1, p.2 + 4) else p)
    (fun p hp => ?_) fun p hp q hq hpq => ?_
  · dsimp only
    split_ifs with h
    · exact (hoff p hp h).1
    · obtain ⟨hp, hon⟩ := Finset.mem_filter.1 hp
      refine Finset.mem_filter.2 ⟨hp, ?_⟩
      unfold on at hon
      split_ifs at hon <;> simp_all
  · dsimp only at hpq
    split_ifs at hpq with h₁ h₂ h₂
    · simpa [Prod.ext_iff] using hpq
    · exact absurd (hpq ▸ hq) (hoff p hp h₁).2
    · exact absurd (hpq ▸ hp) (hoff q hq h₂).2
    · exact hpq

private theorem solves_chosen (hβ : ∀ i < m, ∃ j < N, β (i + 1) j (α j) = true) :
    Solves (14 * N) (16 * (m + 1) + 2) (cell m β) (core N m β).card (chosen N m β α) := by
  refine ⟨card_chosen_le, fun p hp => mem_points.1 (Finset.mem_filter.1 hp).1, fun p h₁ h₂ => ?_,
    fun C hC p hp q hq => ?_⟩
  · -- Every point has the digit `5` or a neighbour with this digit.
    obtain ⟨i, j, q, hq, rfl⟩ := exists_pt p
    obtain ⟨hi, hj, hk⟩ := (mem_points_pt hq).1 (mem_points.2 ⟨h₁, h₂⟩)
    have h := tileAt_check (m := m) (β := β) (Q := fun k t => ∀ q ∈ cells, (k = 2 → q.2 < 2) →
      t q = 5 ∨ ∃ p ∈ around q, (p.1 < 14 ∧ p.2 < 16) ∧ t p = 5 ∧ Joined t p q) i j
        (by decide +kernel) q hq hk
    rcases h with h | ⟨p, -, hp, h, hpq⟩
    · exact Or.inl (mem_chosen_of_five hq hi hj h)
    · have hp := mem_cells.2 hp
      exact Or.inr ⟨pt i j p, mem_chosen_of_five hp hi hj h, (joined_pt i j hp hq).2 hpq⟩
  · have hC : Spreads N m β α C := hC
    rw [hC.iff hβ hp, hC.iff hβ hq]
    exact id

/-! ### From a connected dominating set to an assignment -/

-- A leaf has at most one neighbour, its stem.
private def Leaf (t : ℕ × ℕ → ℕ) (p : ℕ × ℕ) : Prop := t p = 2 ∨ t p = 4 ∨ t p = 6 ∨ t p = 8

private instance instDecidableLeaf (t : ℕ × ℕ → ℕ) (p : ℕ × ℕ) : Decidable (Leaf t p) := by
  unfold Leaf
  infer_instance

private def stem (t : ℕ × ℕ → ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if t p = 2 then (p.1, p.2 + 1) else if t p = 4 then (p.1 - 1, p.2)
  else if t p = 6 then (p.1 + 1, p.2) else if t p = 8 then (p.1, p.2 - 1) else p

private theorem stem_eq_self {p : ℕ × ℕ} (hp : ¬ Leaf t p) : stem t p = p := by
  unfold Leaf at hp
  unfold stem
  split_ifs <;> simp_all

private theorem not_leaf_of_five {p : ℕ × ℕ} (h : t p = 5) : ¬ Leaf t p := by
  simp [Leaf, h]

private theorem Joined.eq_stem {p q : ℕ × ℕ} (h : Joined t p q) (hq : Leaf t q) :
    p = stem t q ∧ ¬ Leaf t p := by
  unfold Leaf at hq
  rcases h with (⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    rcases hq with hq | hq | hq | hq <;> simp_all [hJoin, vJoin, stem, Leaf]

private theorem leaf_pt {i j : ℕ} {p : ℕ × ℕ} (hp : p ∈ cells) :
    Leaf (cell m β) (pt i j p) ↔ Leaf (tileAt m β i j) p := by
  rw [Leaf, cell_pt i j hp, Leaf]

variable {K : ℕ} {T : Finset (ℕ × ℕ)}

-- A connected dominating set with points inside and outside of `A` contains two neighbours of which
-- one lies in `A` and the other does not. Leaves can be ignored.
private theorem Solves.cut (hT : Solves W H t K T) {A : ℕ × ℕ → Prop} {a b : ℕ × ℕ}
    (ha : (a ∈ T ∧ ¬ Leaf t a) ∧ A a) (hb : (b ∈ T ∧ ¬ Leaf t b) ∧ ¬ A b) :
    ∃ p, (p ∈ T ∧ ¬ Leaf t p) ∧ ∃ q, (q ∈ T ∧ ¬ Leaf t q) ∧ Joined t p q ∧ A p ∧ ¬ A q := by
  by_contra! hcon
  have h := hT.conn (fun p => A (stem t p)) (fun p hp q hq hpq hA => ?_) a ha.1.1 b hb.1.1
    (by rw [stem_eq_self ha.1.2]; exact ha.2)
  · rw [stem_eq_self hb.1.2] at h
    exact hb.2 h
  · by_cases hp' : Leaf t p
    · obtain ⟨h₁, h₂⟩ := hpq.symm.eq_stem hp'
      rwa [stem_eq_self h₂, h₁]
    · rw [stem_eq_self hp'] at hA
      by_cases hq' : Leaf t q
      · rwa [← (hpq.eq_stem hq').1]
      · rw [stem_eq_self hq']
        exact hcon p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ hpq hA

-- A connected dominating set contains the neighbour of every leaf.
private theorem Solves.mem_of_leaf (hT : Solves W H t K T) (hW : 3 ≤ W) (hH : 0 < H) {p q : ℕ × ℕ}
    (h₁ : q.1 < W) (h₂ : q.2 < H) (hq : Leaf t q) (hpq : Joined t p q) : p ∈ T := by
  rcases hT.dom q h₁ h₂ with hqT | ⟨r, hr, hrq⟩
  · by_contra hp
    -- Then `q` is the only element of the set, but the points `q` and `p` are not all points.
    have hall := fun r hr => hT.conn (· = q) (fun r hr s hs hrs hrq => by
      subst hrq
      rw [(hrs.symm.eq_stem hq).1, ← (hpq.eq_stem hq).1] at hs
      exact absurd hs hp) q hqT r hr rfl
    have key : ∀ x < W, (x, 0) = q ∨ (x, 0) = p := fun x hx => by
      rcases hT.dom (x, 0) hx hH with h | ⟨r, hr, hrx⟩
      · exact Or.inl (hall _ h)
      · right
        rw [hall r hr] at hrx
        rw [(hrx.symm.eq_stem hq).1, (hpq.eq_stem hq).1]
    have k₀ := key 0 (by omega)
    have k₁ := key 1 (by omega)
    have k₂ := key 2 (by omega)
    simp only [Prod.ext_iff] at k₀ k₁ k₂
    omega
  · rwa [(hpq.eq_stem hq).1, ← (hrq.eq_stem hq).1]

private theorem strand_eq (b : Bool) : strand b = 3 ∨ strand b = 10 := by
  cases b <;> simp [strand]

-- A strand from its topmost switch in row `10` to its last switch in row `16 m + 14`.
private theorem cell_strand {j y : ℕ} (b : Bool) (h₁ : 10 ≤ y) (h₂ : y < 16 * (m + 1)) :
    (y % 4 ≠ 2 → cell m β (14 * j + strand b, y) = 5 ∧
      Leaf (cell m β) (14 * j + (strand b + 1), y) ∧
      Leaf (cell m β) (14 * j + (strand b - 1), y)) ∧
    (y % 8 = 2 → cell m β (14 * j + strand b, y) = 0) ∧
    (y % 8 = 6 → cell m β (14 * j + strand b, y) = 1) := by
  have hk := kind_eq (m := m) (i := y / 16) (by omega)
  have hb := Nat.mod_lt y (by decide : 0 < 16)
  have hs := strand_eq b
  have hy : ∀ c, (14 * j + c, y) = pt (y / 16) j (c, y % 16) := fun c => by
    simp [pt, Nat.div_add_mod]
  have hc : ∀ c < 14, (c, y % 16) ∈ cells := fun c hc => mem_cells.2 ⟨hc, hb⟩
  have h := tileAt_check (m := m) (β := β) (Q := fun k t => ∀ c : Bool, ∀ b < 16,
    k ≠ 2 ∧ (k = 0 → 10 ≤ b) → t (strand c, b) = (if b % 8 = 2 then 0 else if b % 8 = 6 then 1
      else 5) ∧ (b % 4 = 2 ∨ Leaf t (strand c + 1, b) ∧ Leaf t (strand c - 1, b))) (y / 16) j
        (by decide +kernel) b _ hb (by omega)
  rw [hy, hy, hy, leaf_pt (hc _ (by omega)), leaf_pt (hc _ (by omega)),
    cell_pt _ _ (hc _ (by omega)), h.1]
  exact ⟨fun hy => ⟨by split_ifs <;> omega, h.2.resolve_left (by omega)⟩,
    fun hy => by split_ifs <;> omega, fun hy => by split_ifs <;> omega⟩

private theorem eq_of_cell_eq_one {p : ℕ × ℕ} (hp : p ∈ points N m) (h : cell m β p = 1) :
    ∃ j < N, ∃ b, p.1 = 14 * j + strand b ∧ p.2 % 8 = 6 ∧ 14 ≤ p.2 ∧ p.2 < 16 * (m + 1) := by
  obtain ⟨i, j, p, hc, rfl⟩ := exists_pt p
  rw [mem_points_pt hc] at hp
  rw [cell_pt i j hc] at h
  have h := tileAt_check (m := m) (β := β) (Q := fun k t => ∀ p ∈ cells, t p = 1 →
    k ≠ 2 ∧ (∃ b, p.1 = strand b) ∧ p.2 % 8 = 6 ∧ (k = 0 → 14 ≤ p.2)) i j (by decide +kernel) p hc h
  have hk := kind_eq hp.1
  rw [mem_cells] at hc
  obtain ⟨h₁, ⟨b, hb⟩, h₂, h₃⟩ := h
  refine ⟨j, hp.2.1, b, by rw [← hb]; rfl, ?_⟩
  simp only [pt]
  omega

-- A connected dominating set of the picture whose size does not exceed the bound.
private abbrev Tight (N m : ℕ) (β : ℕ → ℕ → Bool → Bool) (T : Finset (ℕ × ℕ)) : Prop :=
  Solves (14 * N) (16 * (m + 1) + 2) (cell m β) (core N m β).card T

-- It contains all forced points, because they are the stems of leaves.
private theorem mem_of_five (hT : Tight N m β T) {p : ℕ × ℕ} (hp : p ∈ points N m)
    (h5 : cell m β p = 5) : p ∈ T := by
  have hpN := mem_points.1 hp
  obtain ⟨i, j, p, hc, rfl⟩ := exists_pt p
  rw [mem_points_pt hc] at hp
  rw [cell_pt i j hc] at h5
  obtain ⟨q, -, hq, hk, hl, hpq⟩ := tileAt_check (m := m) (β := β) (Q := fun k t => ∀ p ∈ cells,
    t p = 5 → ∃ q ∈ around p, (q.1 < 14 ∧ q.2 < 16) ∧ (k = 2 → q.2 < 2) ∧ Leaf t q ∧ Joined t p q)
      i j (by decide +kernel) p hc h5
  have hq := mem_cells.2 hq
  have hq' := mem_points.1 ((mem_points_pt (N := N) hq).2 ⟨hp.1, hp.2.1, hk⟩)
  exact hT.mem_of_leaf (by omega) (by omega) hq'.1 hq'.2 ((leaf_pt hq).2 hl)
    ((joined_pt i j hc hq).2 hpq)

-- For example, it contains the point `(1, 15)` of the horizontal piece of every tile.
private theorem base_mem (hT : Tight N m β T) {i j : ℕ} (hi : i ≤ m) (hj : j < N) :
    pt i j (1, 15) ∈ T ∧ ¬ Leaf (cell m β) (pt i j (1, 15)) := by
  have h : cell m β (pt i j (1, 15)) = 5 := by
    rw [cell_pt i j (by decide), (tileAt_wall β j hi (by decide)).1]
  have := kind_eq (m := m) (i := i) (by omega)
  exact ⟨mem_of_five hT ((mem_points_pt (by decide)).2 ⟨by omega, hj, by omega⟩) h,
    not_leaf_of_five h⟩

-- It contains one of any two consecutive switches of a strand.
private theorem mem_or_mem (hT : Tight N m β T) {j y : ℕ} (hj : j < N) (b : Bool) (hy : y % 4 = 2)
    (h₁ : 10 ≤ y) (h₂ : y + 4 < 16 * (m + 1)) :
    (14 * j + strand b, y) ∈ T ∨ (14 * j + strand b, y + 4) ∈ T := by
  have hs := strand_eq b
  have hwire := fun c (h : 0 < c ∧ c < 4) =>
    (cell_strand (m := m) (β := β) (j := j) (y := y + c) b (by omega) (by omega)).1 (by omega)
  have h5 := (hwire 2 (by decide)).1
  obtain ⟨⟨x, z⟩, -, q, ⟨hq, hlq⟩, hpq, ⟨rfl, hz, hz'⟩, hB⟩ := hT.cut
    (A := fun p => p.1 = 14 * j + strand b ∧ y < p.2 ∧ p.2 < y + 4)
    (a := (14 * j + strand b, y + 2)) ⟨⟨mem_of_five hT (mem_points.2 ⟨by dsimp only; omega,
      by dsimp only; omega⟩) h5, not_leaf_of_five h5⟩, by dsimp only; omega⟩
    ⟨base_mem hT (Nat.zero_le m) hj, by simp only [pt]; omega⟩
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hz
  have hw := (hwire (c + 1) (by omega)).2
  rcases hpq with (⟨rfl, -⟩ | ⟨rfl, -⟩) | ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd hw.1 hlq
  · have : y + c + 1 + 1 = y + 4 := by omega
    exact Or.inr (by rwa [← this])
  · obtain rfl : q = (14 * j + (strand b - 1), y + (c + 1)) := by
      simp only [Prod.ext_iff] at h ⊢
      omega
    exact absurd hw.2 hlq
  · obtain rfl : q = (14 * j + strand b, y) := by
      simp only [Prod.ext_iff] at h ⊢
      omega
    exact Or.inl hq

-- Within the bound, it does not contain both a switch `1` and the switch `0` above it.
private theorem not_mem_of_mem (hT : Tight N m β T) {p : ℕ × ℕ} (hp : p ∈ T)
    (h1 : cell m β p = 1) : (p.1, p.2 - 4) ∉ T := by
  classical
  have hmate : ∀ q ∈ points N m, cell m β q = 1 → 4 ≤ q.2 ∧ cell m β (q.1, q.2 - 4) = 0 ∧
      (q ∉ T → (q.1, q.2 - 4) ∈ T) := by
    intro q hq h
    obtain ⟨j, hj, b, h₁, h₂, h₃, h₄⟩ := eq_of_cell_eq_one hq h
    have h := mem_or_mem hT (y := q.2 - 4) hj b (by omega) (by omega) (by omega)
    rw [← h₁, Nat.sub_add_cancel (by omega)] at h
    refine ⟨by omega, ?_, h.resolve_right⟩
    rw [h₁]
    exact (cell_strand b (by omega) (by omega)).2.1 (by omega)
  -- The map `f` embeds the points of the core into the set, so it reaches all of its elements.
  let f : ℕ × ℕ → ℕ × ℕ := fun q => if q ∈ T then q else (q.1, q.2 - 4)
  have hf : ∀ q ∈ core N m β, f q = q ∧ q ∈ T ∧ cell m β (f q) ≠ 0 ∨
      f q = (q.1, q.2 - 4) ∧ q ∉ T ∧ f q ∈ T ∧ 4 ≤ q.2 ∧ cell m β (f q) = 0 := by
    intro q hq
    obtain ⟨hq, h⟩ := Finset.mem_filter.1 hq
    by_cases hqT : q ∈ T
    · have hfq : f q = q := by simp [f, hqT]
      exact Or.inl ⟨hfq, hqT, by rw [hfq]; omega⟩
    · have hfq : f q = (q.1, q.2 - 4) := by simp [f, hqT]
      obtain ⟨h₁, h₂, h₃⟩ := hmate q hq (h.resolve_left fun h => hqT (mem_of_five hT hq h))
      exact Or.inr ⟨hfq, hqT, by rw [hfq]; exact h₃ hqT, h₁, by rw [hfq]; exact h₂⟩
  have hinj : Set.InjOn f (core N m β) := by
    intro q hq r hr hqr
    rcases hf q hq with ⟨h₁, -, h₂⟩ | ⟨h₁, -, -, h₂, h₃⟩ <;>
      rcases hf r hr with ⟨h₁', -, h₂'⟩ | ⟨h₁', -, -, h₂', h₃'⟩
    · rw [← h₁, ← h₁', hqr]
    · exact absurd (hqr ▸ h₃') h₂
    · exact absurd (hqr ▸ h₃) h₂'
    · rw [h₁, h₁', Prod.ext_iff] at hqr
      simp only [Prod.ext_iff] at hqr ⊢
      omega
  have himage : (core N m β).image f = T := by
    refine Finset.eq_of_subset_of_card_le (fun q hq => ?_) ?_
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hq
      rcases hf r hr with ⟨h₁, h₂, -⟩ | ⟨-, -, h, -⟩
      · rwa [h₁]
      · exact h
    · rw [Finset.card_image_of_injOn hinj]
      exact hT.card_le
  have hpm := hmate p (mem_points.2 (hT.lt p hp)) h1
  intro hp'
  rw [← himage] at hp'
  obtain ⟨q, hq, hqp⟩ := Finset.mem_image.1 hp'
  rcases hf q hq with ⟨-, -, h⟩ | ⟨h₁, h₂, -, h₃, -⟩
  · exact h (hqp ▸ hpm.2.1)
  · refine h₂ ?_
    rw [h₁, Prod.ext_iff] at hqp
    obtain rfl : q = p := by
      simp only [Prod.ext_iff] at hqp ⊢
      omega
    exact hp

private theorem strand_not_mem (hT : Tight N m β T) {j n : ℕ} (b : Bool) (hn : n ≤ 2 * m)
    (h : (14 * j + strand b, 8 * n + 14) ∈ T) : (14 * j + strand b, 8 * n + 10) ∉ T :=
  not_mem_of_mem hT h ((cell_strand b (by omega) (by omega)).2.2 (by omega))

-- With a switch `1`, it contains the topmost switch `1` of the strand.
private theorem strand_mem (hT : Tight N m β T) {j n : ℕ} (hj : j < N) (b : Bool) (hn : n ≤ 2 * m)
    (h : (14 * j + strand b, 8 * n + 14) ∈ T) : (14 * j + strand b, 14) ∈ T := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact ih (by omega) ((mem_or_mem hT hj b (by omega) (by omega) (by omega)).resolve_right
      (strand_not_mem hT b hn h))

-- The edges inside of a tile whose endpoints are not leaves.
private def inner (t : ℕ × ℕ → ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (cells.flatMap fun p => [(p, (p.1 + 1, p.2)), (p, (p.1, p.2 + 1))]).filter fun e =>
    decide ((e.2.1 < 14 ∧ e.2.2 < 16) ∧ Step t e.1 e.2 ∧ ¬ Leaf t e.1 ∧ ¬ Leaf t e.2)

-- An edge of the picture lies inside of a tile or leads to the next tile on the right or below.
private theorem Step.inner_or {i j : ℕ} {p q : ℕ × ℕ} (hp : p ∈ cells)
    (h : Step (cell m β) (pt i j p) q) (hlp : ¬ Leaf (cell m β) (pt i j p))
    (hlq : ¬ Leaf (cell m β) q) :
    (∃ q' ∈ cells, (p, q') ∈ inner (tileAt m β i j) ∧ q = pt i j q') ∨
      p.1 = 13 ∧ q = pt i (j + 1) (0, p.2) ∨ p.2 = 15 ∧ q = pt (i + 1) j (p.1, 0) := by
  have hc := mem_cells.1 hp
  have key : ∀ q' ∈ [(p.1 + 1, p.2), (p.1, p.2 + 1)], q' ∈ cells → q = pt i j q' →
      ∃ q' ∈ cells, (p, q') ∈ inner (tileAt m β i j) ∧ q = pt i j q' := by
    rintro q' hq' hq rfl
    exact ⟨q', hq, List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨p, hp, by simpa using hq'⟩,
      decide_eq_true ⟨mem_cells.1 hq, (step_pt i j hp hq).1 h, (leaf_pt hp).not.1 hlp,
        (leaf_pt hq).not.1 hlq⟩⟩, rfl⟩
  rcases h with ⟨hq, -⟩ | ⟨hq, -⟩
  · by_cases hp' : p.1 = 13
    · exact Or.inr (Or.inl ⟨hp', hq.trans (by simp [pt]; omega)⟩)
    · exact Or.inl (key (p.1 + 1, p.2) (by simp) (mem_cells.2 ⟨by dsimp only; omega, hc.2⟩) hq)
  · by_cases hp' : p.2 = 15
    · exact Or.inr (Or.inr ⟨hp', hq.trans (by simp [pt]; omega)⟩)
    · exact Or.inl (key (p.1, p.2 + 1) (by simp) (mem_cells.2 ⟨hc.1, by dsimp only; omega⟩) hq)

-- Let `R` be a set of points that does not separate neighbouring tiles. If a connected dominating
-- set has points inside and outside of `R`, then it contains both endpoints of an edge inside of a
-- tile that leads from `R` to its complement.
private theorem cut_tiles (hT : Tight N m β T) {R : ℕ → ℕ → ℕ × ℕ → Bool}
    (h₁ : ∀ i j b, b < 16 → R i j (13, b) = R i (j + 1) (0, b))
    (h₂ : ∀ i j a, a < 14 → R i j (a, 15) = R (i + 1) j (a, 0)) {i j i' j' : ℕ} {a b : ℕ × ℕ}
    (ha : a ∈ cells ∧ (pt i j a ∈ T ∧ ¬ Leaf (cell m β) (pt i j a)) ∧ R i j a = true)
    (hb : b ∈ cells ∧ (pt i' j' b ∈ T ∧ ¬ Leaf (cell m β) (pt i' j' b)) ∧ R i' j' b = false) :
    ∃ i j, ∃ e ∈ inner (tileAt m β i j), pt i j e.1 ∈ T ∧ pt i j e.2 ∈ T ∧
      R i j e.1 ≠ R i j e.2 := by
  let R' : ℕ × ℕ → Bool := fun p => R (p.2 / 16) (p.1 / 14) (p.1 % 14, p.2 % 16)
  have hR : ∀ {i j p}, p ∈ cells → R' (pt i j p) = R i j p := fun {i j p} hp => by
    obtain ⟨e₁, e₂, e₃, e₄⟩ := pt_div_mod i j hp
    simp only [R', e₁, e₂, e₃, e₄]
  have key : ∀ p, (p ∈ T ∧ ¬ Leaf (cell m β) p) → ∀ q, (q ∈ T ∧ ¬ Leaf (cell m β) q) →
      Step (cell m β) p q → R' p ≠ R' q → ∃ i j, ∃ e ∈ inner (tileAt m β i j),
        pt i j e.1 ∈ T ∧ pt i j e.2 ∈ T ∧ R i j e.1 ≠ R i j e.2 := by
    intro p hp q hq hpq hne
    obtain ⟨i, j, p, hc, rfl⟩ := exists_pt p
    have hc' := mem_cells.1 hc
    rcases hpq.inner_or hc hp.2 hq.2 with ⟨q', hq', he, rfl⟩ | ⟨hp', rfl⟩ | ⟨hp', rfl⟩
    · rw [hR hc, hR hq'] at hne
      exact ⟨i, j, _, he, hp.1, hq.1, hne⟩
    · rw [hR hc, hR (p := (0, p.2)) (mem_cells.2 ⟨Nat.succ_pos _, hc'.2⟩), ← h₁ _ _ _ hc'.2,
        ← hp'] at hne
      exact absurd rfl hne
    · rw [hR hc, hR (p := (p.1, 0)) (mem_cells.2 ⟨hc'.1, Nat.succ_pos _⟩), ← h₂ _ _ _ hc'.1,
        ← hp'] at hne
      exact absurd rfl hne
  obtain ⟨p, hp, q, hq, hpq, hA, hB⟩ := hT.cut (A := fun p => R' p = true)
    ⟨ha.2.1, (hR ha.1).trans ha.2.2⟩ ⟨hb.2.1, by rw [hR hb.1, hb.2.2]; simp⟩
  rcases hpq with hpq | hpq
  · exact key p hp q hq hpq fun h => hB (h ▸ hA)
  · exact key q hq p hp hpq fun h => hB (h ▸ hA)

-- The arch in the first row of tiles joins the two strands of a variable: the topmost switch of one
-- of them is chosen.
private theorem arch (hT : Tight N m β T) {j : ℕ} (hj : j < N) :
    ∃ b, (14 * j + strand b, 10) ∈ T := by
  -- The points of the arch.
  let A : ℕ × ℕ → Bool := fun p => decide (0 < p.1) && decide (p.1 < 13) && (decide (p.2 < 5) ||
    decide (p.2 < 8) && (decide (p.1 < 4) || decide (9 < p.1)) ||
      decide (p.2 < 10) && (p.1 == 3 || p.1 == 10))
  have h5 : cell m β (pt 0 j (3, 0)) = 5 := by
    rw [cell_pt 0 j (by decide)]
    exact tileAt_check (Q := fun k t => k = 0 → t (3, 0) = 5) 0 j (by decide +kernel) rfl
  obtain ⟨i, j', e, he, -, he₂, hne⟩ := cut_tiles hT
    (R := fun i j' p => decide (i = 0 ∧ j' = j) && A p) (by simp [A]) (by simp [A])
    ⟨by decide, ⟨mem_of_five hT ((mem_points_pt (by decide)).2 ⟨by omega, hj, by simp [kind]⟩) h5,
      not_leaf_of_five h5⟩, by simp [A]⟩ ⟨by decide, base_mem hT (Nat.zero_le m) hj, by simp [A]⟩
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j' = j := by
    by_contra h
    simp [h] at hne
  obtain ⟨b, hb⟩ := tileAt_check (m := m) (β := β) (Q := fun k t => k = 0 → ∀ e ∈ inner t,
    A e.1 ≠ A e.2 → ∃ b, e.2 = (strand b, 10)) 0 j' (by decide +kernel) rfl e he
      (by simpa using hne)
  exact ⟨b, by simpa [hb, pt] using he₂⟩

-- The part of the tile of a clause that belongs to the horizontal piece above, where `s` and `s'`
-- say whether the switches `0` in row `2` of the two strands are chosen.
private def upper (s s' : Bool) (p : ℕ × ℕ) : Bool :=
  decide (p.2 ≤ 2) ||
    decide (p.2 ≤ 5) && ([1, 5, 8, 12].contains p.1 || p.1 == 3 && s || p.1 == 10 && s') ||
    p.2 == 6 && [1, 2, 11, 12].contains p.1 || p.2 == 7 && [1, 12].contains p.1

-- An edge between the two parts of the tile leads down from a switch `0` in row `2` that is not
-- chosen, or it ends at a switch `1` in row `6`, and then the switch `0` above is chosen or the
-- literal of the strand occurs in the clause.
private theorem inner_upper {i j : ℕ} (hi : i < m) {s : Bool → Bool} {e : (ℕ × ℕ) × (ℕ × ℕ)}
    (he : e ∈ inner (tileAt m β (i + 1) j))
    (hne : upper (s true) (s false) e.1 ≠ upper (s true) (s false) e.2) :
    ∃ b, e.1 = (strand b, 2) ∧ s b = false ∨
      (e.1 = (strand b, 6) ∨ e.2 = (strand b, 6)) ∧ (s b = true ∨ β (i + 1) j b = true) := by
  have key : ∀ l r s s' : Bool, ∀ e ∈ inner (tile 1 l r), upper s s' e.1 ≠ upper s s' e.2 →
      ∃ b, e.1 = (strand b, 2) ∧ cond b s s' = false ∨
        (e.1 = (strand b, 6) ∨ e.2 = (strand b, 6)) ∧ (cond b s s' = true ∨ cond b l r = true) := by
    decide +kernel
  rw [tileAt, kind_succ hi] at he
  obtain ⟨b, h⟩ := key _ _ _ _ e he hne
  exact ⟨b, by cases b <;> exact h⟩

-- For every clause, the switch `1` in row `6` of the strand of one of its literals is chosen,
-- because nothing else joins the horizontal piece above the tiles of the clause to the rest.
private theorem exists_switch (hT : Tight N m β T) {i : ℕ} (hi : i < m) (hN : 0 < N) :
    ∃ j < N, ∃ b, β (i + 1) j b = true ∧ (14 * j + strand b, 8 * (2 * i + 1) + 14) ∈ T := by
  classical
  let S : ℕ → Bool → Bool := fun j b => decide (pt (i + 1) j (strand b, 2) ∈ T)
  have h₀ : ∀ b < 16, ∀ s s', upper s s' (13, b) = upper false false (0, b) ∧
      upper s s' (0, b) = upper false false (0, b) := by
    decide
  have h₁ : ∀ a < 14, ∀ s s', upper s s' (a, 15) = false ∧ upper s s' (a, 0) = true := by decide
  obtain ⟨i', j, e, he, he₁, he₂, hne⟩ := cut_tiles hT
    (R := fun i' j p => decide (i' ≤ i) || decide (i' = i + 1) && upper (S j true) (S j false) p)
    (fun i' j b hb => by
      rw [(h₀ b hb _ _).1, (h₀ b hb (S (j + 1) true) (S (j + 1) false)).2])
    (fun i' j a ha => by
      rw [(h₁ a ha _ _).1, (h₁ a ha _ _).2, Bool.and_false, Bool.or_false, Bool.and_true,
        ← Bool.decide_or]
      exact decide_eq_decide.2 (by omega)) (i := 0) (j := 0) (i' := i + 1) (j' := 0)
    ⟨by decide, base_mem hT (Nat.zero_le m) hN, by simp⟩
    ⟨by decide, base_mem hT hi hN, by simp [upper]⟩
  obtain rfl : i' = i + 1 := by
    by_contra h
    simp [h] at hne
  have hj : j < N := by
    have h := (hT.lt _ he₁).1
    simp only [pt] at h
    omega
  have hpt : ∀ b, pt (i + 1) j (strand b, 6) = (14 * j + strand b, 8 * (2 * i + 1) + 14) ∧
      pt (i + 1) j (strand b, 2) = (14 * j + strand b, 8 * (2 * i + 1) + 10) := fun b => by
    simp [pt]
    omega
  obtain ⟨b, ⟨h, hs⟩ | ⟨h, hs⟩⟩ := inner_upper hi (s := S j) he (by simpa using hne)
  · exact absurd (h ▸ he₁) (of_decide_eq_false hs)
  · have h6 : pt (i + 1) j (strand b, 6) ∈ T := h.elim (fun h => h ▸ he₁) fun h => h ▸ he₂
    rw [(hpt b).1] at h6
    refine ⟨j, hj, b, hs.resolve_left fun hs => ?_, h6⟩
    have h2 := of_decide_eq_true hs
    rw [(hpt b).2] at h2
    exact strand_not_mem hT b (by omega) h6 h2

-- The topmost switches of the strands encode an assignment that satisfies all clauses.
private theorem exists_assignment (hT : Tight N m β T) (hN : 0 < N) :
    ∃ α : ℕ → Bool, ∀ i < m, ∃ j < N, β (i + 1) j (α j) = true := by
  classical
  refine ⟨fun j => decide ((14 * j + strand true, 14) ∈ T), fun i hi => ?_⟩
  obtain ⟨j, hj, b, hβ, h⟩ := exists_switch hT hi hN
  have h := strand_mem hT hj b (by omega) h
  have hnot := fun b (h : (14 * j + strand b, 14) ∈ T) => strand_not_mem hT (n := 0) b (by omega) h
  refine ⟨j, hj, ?_⟩
  dsimp only
  cases b
  · -- The topmost switch `0` of the strand of the positive literal is chosen.
    obtain ⟨b, hb⟩ := arch hT hj
    cases b
    · exact absurd hb (hnot false h)
    · rwa [decide_eq_false fun h => hnot true h hb]
  · rwa [decide_eq_true h]

/-! ### The instance -/

-- The instance for `m` clauses in `N` variables, where `β (i + 1) j b` says whether the clause `i`
-- contains the literal of the variable `j` that is true for the value `b`.
private def inst (N m : ℕ) (β : ℕ → ℕ → Bool → Bool) : ConnectedDominatingSetInstance :=
  let W := 14 * N
  let H := 16 * (m + 1) + 2
  (H * W, drawnEdges W H (cell m β),
    ((List.range (H * W)).flatMap fun v =>
      if cell m β (pos W v) == 5 || cell m β (pos W v) == 1 then [v] else []).length)

private theorem bound_eq (hN : 0 < N) : (inst N m β).2.2 = (core N m β).card := by
  have hW : 0 < 14 * N := by omega
  have hsum : ((Finset.range ((16 * (m + 1) + 2) * (14 * N))).filter fun v =>
      cell m β (pos (14 * N) v) = 5 ∨ cell m β (pos (14 * N) v) = 1).card =
        (inst N m β).2.2 := by
    rw [Finset.card_filter, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
    simp only [inst, List.length_flatMap]
    refine congrArg List.sum (List.map_congr_left fun v _ => ?_)
    split_ifs <;> simp_all
  rw [← hsum]
  refine Finset.card_nbij' (pos (14 * N)) (fun p => 14 * N * p.2 + p.1) (fun v hv => ?_)
    (fun p hp => ?_) (fun v _ => ((pos_eq_iff hW).1 rfl).1.symm) fun p hp => ?_
  · obtain ⟨hv, h⟩ := Finset.mem_filter.1 hv
    exact Finset.mem_filter.2 ⟨mem_points.2 (pos_lt hW (Finset.mem_range.1 hv)), h⟩
  · obtain ⟨hp, h⟩ := Finset.mem_filter.1 hp
    have hpos := (pos_eq_iff hW (v := 14 * N * p.2 + p.1)).2 ⟨rfl, (mem_points.1 hp).1⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_pos hW ?_), ?_⟩ <;> rw [hpos]
    · exact (mem_points.1 hp).2
    · exact h
  · exact (pos_eq_iff hW).2 ⟨rfl, (mem_points.1 (Finset.mem_filter.1 hp).1).1⟩

private theorem wellFormed_inst (hN : 0 < N) : WellFormed (inst N m β) := by
  classical
  have hW : 0 < 14 * N := by omega
  refine ⟨wellFormed_drawn (by omega) _, ?_, ?_, isPlanar_drawn hW _, fun v => ?_⟩
  · rw [bound_eq hN, Finset.card_pos]
    refine ⟨pt 0 0 (1, 15), Finset.mem_filter.2 ⟨(mem_points_pt (by decide)).2 ⟨by omega, hN,
      by simp [kind]⟩, Or.inl ?_⟩⟩
    rw [cell_pt 0 0 (by decide), (tileAt_wall β 0 (Nat.zero_le m) (by decide)).1]
  · rw [bound_eq hN]
    refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
    simp [points, inst, Nat.mul_comm]
  · exact degree_drawn_le hW v

private theorem feasible_inst_iff (hN : 0 < N) :
    ConnectedDominatingSetFeasible (inst N m β) ↔
      ∃ α : ℕ → Bool, ∀ i < m, ∃ j < N, β (i + 1) j (α j) = true := by
  refine (feasible_drawn_iff (W := 14 * N) (H := 16 * (m + 1) + 2) (K := (inst N m β).2.2)
    (by omega) (by omega)).trans ?_
  rw [bound_eq hN]
  exact ⟨fun ⟨T, hT⟩ => exists_assignment hT hN, fun ⟨α, hα⟩ => ⟨_, solves_chosen hα⟩⟩

/-! ### Writing the instance in polynomial time -/

section Raw

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

-- Case distinctions on a Boolean, and on a natural number with a constant bound.
private theorem raw_bool {g : α → Bool} (hg : PolyRaw g) {f : Bool → α → β}
    (hf : ∀ b, PolyRaw (f b)) : PolyRaw fun a => f (g a) a :=
  (hg.ite (hf true) (hf false)).congr fun a => by cases g a <;> rfl

private theorem raw_lt {g : α → ℕ} (hg : PolyRaw g) (n : ℕ) (hn : ∀ a, g a < n) {f : ℕ → α → β}
    (hf : ∀ k, PolyRaw (f k)) : PolyRaw fun a => f (g a) a := by
  have key : ∀ n, PolyRaw fun a => if g a < n then f (g a) a else f 0 a := by
    intro n
    induction n with
    | zero => exact (hf 0).congr fun a => by simp
    | succ n ih =>
      refine (((hg.pair (.const n)).comp .natEq).ite (hf n) ih).congr fun a => ?_
      by_cases h : g a = n
      · simp [h]
      · simp [h, Nat.lt_iff_le_and_ne]
  exact (key n).congr fun a => by simp [hn a]

end Raw

private theorem raw_tile {α : Type} [BitstringEncoding α] {k a b : α → ℕ} {l r : α → Bool}
    (hk : PolyRaw k) (hl : PolyRaw l) (hr : PolyRaw r) (ha : PolyRaw a) (hb : PolyRaw b)
    (hk' : ∀ x, k x < 3) (ha' : ∀ x, a x < 14) (hb' : ∀ x, b x < 16) :
    PolyRaw fun x => tile (k x) (l x) (r x) (a x, b x) :=
  raw_lt hk 3 hk' fun k => raw_bool hl fun l => raw_bool hr fun r => raw_lt ha 14 ha' fun a =>
    raw_lt hb 16 hb' fun b => .const (tile k l r (a, b))

private theorem cell_lt (p : ℕ × ℕ) : cell m β p < 10 := by
  unfold cell tileAt tile
  dsimp only
  split_ifs <;> first | decide | exact Nat.mod_lt _ (by decide)

-- For a bit string `w` that encodes a formula with `m > 0` clauses, `padDense w` is the bit string
-- `1ⁿ 0 1ᵐ 0 v` with `n = |w| / 2`, where the bits `2 n i + 2 j` and `2 n i + 2 j + 1` of `v` say
-- whether the clause `i` contains the variable `j` and its negation. It is empty if there is no
-- clause. The pair `x` of `w` and `padDense w` yields the number of clauses and their literals.
private def clauses (x : List Bool × List Bool) : ℕ :=
  (x.2.length - (x.1.length / 2 + 2)) / (2 * (x.1.length / 2) + 1)

private def literal (x : List Bool × List Bool) (i j : ℕ) (b : Bool) : Bool :=
  x.2.getD (x.1.length / 2 + clauses x + 2 +
    ((i - 1) * (2 * (x.1.length / 2)) + (2 * j + if b then 0 else 1))) false

private def emit (x : List Bool × List Bool) : ConnectedDominatingSetInstance :=
  inst (max (x.1.length / 2) 1) (clauses x) (literal x)

private theorem raw_emit : PolyRaw emit := by
  let A := List Bool × List Bool
  have hn : PolyRaw fun x : A => x.1.length / 2 := (PolyRaw.fst.comp .length).natDiv (.const 2)
  have hm : PolyRaw clauses :=
    ((PolyRaw.snd.comp .length).natSub (hn.natAdd (.const 2))).natDiv
      (((PolyRaw.const 2).natMul hn).natAdd (.const 1))
  have hN : PolyRaw fun x : A => max (x.1.length / 2) 1 :=
    (hn.natAdd ((PolyRaw.const 1).natSub hn)).congr fun x => by omega
  have hW := (PolyRaw.const (α := A) 14).natMul hN
  have hH := ((PolyRaw.const 16).natMul (hm.natAdd (.const 1))).natAdd (.const 2)
  have hW' : PolyRaw fun a : A × ℕ => 14 * max (a.1.1.length / 2) 1 := PolyRaw.fst.comp hW
  have hH' : PolyRaw fun a : A × ℕ => 16 * (clauses a.1 + 1) + 2 := PolyRaw.fst.comp hH
  have hmod : ∀ {f g : A × ℕ → ℕ}, PolyRaw f → PolyRaw g → PolyRaw fun a => f a % g a :=
    fun hf hg => (hf.pair hg).comp BinaryNatArith.natMod_raw
  have hget : PolyRaw fun p : List Bool × ℕ => p.1.getD p.2 false :=
    (PolyRaw.dropTakeOne.comp (.of_bits (FrameLoop.polyHead polyId))).congr fun p => by
      simp [List.headD_eq_head?_getD, List.head?_eq_getElem?]
  have hlit : ∀ {f g : A × ℕ → ℕ}, PolyRaw f → PolyRaw g → ∀ b,
      PolyRaw fun a => literal a.1 (f a) (g a) b := fun hf hg b =>
    ((PolyRaw.fst.comp .snd).pair ((((PolyRaw.fst.comp hn).natAdd (.comp .fst hm)).natAdd
      (.const 2)).natAdd (((hf.natSub (.const 1)).natMul ((PolyRaw.const 2).natMul
        (.comp .fst hn))).natAdd (((PolyRaw.const 2).natMul hg).natAdd (.const _))))).comp hget
  -- The digit at a vertex.
  have hcell : ∀ {v : A × ℕ → ℕ}, PolyRaw v → PolyRaw fun a =>
      cell (clauses a.1) (literal a.1) (pos (14 * max (a.1.1.length / 2) 1) (v a)) := by
    intro v hv
    have hx := hmod hv hW'
    have hy := hv.natDiv hW'
    have hi := hy.natDiv (.const 16)
    have hj := hx.natDiv (.const 14)
    have hk : PolyRaw fun a : A × ℕ =>
        kind (clauses a.1) (v a / (14 * max (a.1.1.length / 2) 1) / 16) :=
      (((hi.pair (.const 0)).comp .natEq).ite (.const 0)
        (((hi.pair ((PolyRaw.comp .fst hm).natAdd (.const 1))).comp .natLt).ite (.const 1)
          (.const 2))).congr fun a => by simp [kind, Nat.lt_succ_iff]
    refine raw_tile hk (hlit hi hj true) (hlit hi hj false) (hmod hx (.const 14))
      (hmod hy (.const 16)) (fun a => ?_) (fun a => Nat.mod_lt _ (by decide))
        fun a => Nat.mod_lt _ (by decide)
    unfold kind
    split_ifs <;> decide
  -- The list of vertices, whose length is bounded by a polynomial in the length of the input.
  have hrange : PolyRaw fun x : A => List.range
      ((16 * (clauses x + 1) + 2) * (14 * max (x.1.length / 2) 1)) := by
    refine .range (hH.natMul hW) ((16 * (Polynomial.X + 1) + 2) * (14 * (Polynomial.X + 1)))
      fun x => ?_
    have h₁ : x.1.length + x.2.length ≤ (bitEncode x).length := by
      have h₁ := PolyRaw.length_le_encode_list x.1
      have h₂ := PolyRaw.length_le_encode_list x.2
      rw [PolyRaw.encode_prod, List.length_append, length_delimit]
      omega
    have h₂ : clauses x ≤ x.2.length := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hv : PolyRaw fun a : A × ℕ => a.2 := .snd
  have hr := hv.natAdd (.const 1)
  have hd := hv.natAdd hW'
  have hjoin : ∀ {v : A × ℕ → ℕ} (J : ℕ → ℕ → Bool), PolyRaw v → PolyRaw fun a =>
      J (cell (clauses a.1) (literal a.1) (pos (14 * max (a.1.1.length / 2) 1) a.2))
        (cell (clauses a.1) (literal a.1) (pos (14 * max (a.1.1.length / 2) 1) (v a))) :=
    fun J hv' => raw_lt (hcell hv) 10 (fun _ => cell_lt _) fun r =>
      raw_lt (hcell hv') 10 (fun _ => cell_lt _) fun s => .const (J r s)
  have hright := ((((hmod hv hW').natAdd (.const 1)).pair hW').comp .natLt).boolOp (· && ·)
    (hjoin hJoin hr)
  have hdown := ((((hv.natDiv hW').natAdd (.const 1)).pair hH').comp .natLt).boolOp (· && ·)
    (hjoin vJoin hd)
  have hedges : PolyRaw fun x : A => drawnEdges (14 * max (x.1.length / 2) 1)
      (16 * (clauses x + 1) + 2) (cell (clauses x) (literal x)) := by
    unfold drawnEdges
    exact hrange.listFlatMap (f := fun x v => _) ((hright.ite (.singleton (hv.pair hr)) .nil).append
      (hdown.ite (.singleton (hv.pair hd)) .nil))
  exact (hH.natMul hW).pair (hedges.pair ((hrange.listFlatMap (f := fun x v => _) ((raw_lt
    (hcell hv) 10 (fun _ => cell_lt _) fun r => .const (r == 5 || r == 1)).ite (.singleton hv)
      .nil)).comp .length))

/-! ### The reduction -/

private theorem padDense_eq {w : List Bool} (hw : DenseSAT.decodeCNF w ≠ []) :
    padDense w = (List.replicate (w.length / 2) true ++ false ::
      (List.replicate (DenseSAT.decodeCNF w).length true ++ [false])) ++
        paddedBits (w.length / 2) (DenseSAT.decodeCNF w) := by
  simp [padDense, hw]

private theorem clauses_padDense (w : List Bool) :
    clauses (w, padDense w) = (DenseSAT.decodeCNF w).length := by
  by_cases hw : DenseSAT.decodeCNF w = []
  · simp [clauses, padDense, hw]
  · have h : (paddedBits (w.length / 2) (DenseSAT.decodeCNF w)).length =
        (DenseSAT.decodeCNF w).length * (2 * (w.length / 2)) := by
      rw [paddedBits, List.length_flatMap, List.map_congr_left fun c hc =>
        length_padClause (decodeCNF_clause_length_le w c hc)]
      simp
    rw [clauses, padDense_eq hw]
    refine Nat.div_eq_of_eq_mul_left (Nat.succ_pos _) ?_
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil, h,
      Nat.mul_succ]
    omega

private theorem literal_padDense {w : List Bool} {i j : ℕ}
    (hi : i < (DenseSAT.decodeCNF w).length) (hj : j < w.length / 2) (b : Bool) :
    literal (w, padDense w) (i + 1) j b = true ↔
      (DenseSAT.decodeCNF w)[i][j]? = some (some b) := by
  have hw : DenseSAT.decodeCNF w ≠ [] := by
    intro h
    simp [h] at hi
  have hc : (2 * j + if b then 0 else 1) < 2 * (w.length / 2) := by split_ifs <;> omega
  have h := getD_paddedBits (decodeCNF_clause_length_le w) hi hc
  rw [show (2 * j + if b then 0 else 1) / 2 = j by split_ifs <;> omega,
    show decide ((2 * j + if b then 0 else 1) % 2 = 0) = b by cases b <;> simp] at h
  rw [← h, literal, clauses_padDense, padDense_eq hw, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), Nat.add_sub_cancel]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  rw [show ∀ a b c : ℕ, a + b + 2 + c - (a + (b + (0 + 1) + 1)) = c by omega]

private theorem feasible_emit_iff (w : List Bool) :
    ConnectedDominatingSetFeasible (emit (w, padDense w)) ↔ DenseSAT.SAT w := by
  rw [emit, feasible_inst_iff (by omega), clauses_padDense]
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨(List.range (w.length / 2)).map α, fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    obtain ⟨j, hj, h⟩ := hα i hi
    have hn := (decodeCNF_nonempty_length (w := w) (by
      rw [List.isEmpty_eq_false_iff]
      exact List.ne_nil_of_mem hc)).2
    dsimp only at hj
    have hj : j < w.length / 2 := by omega
    exact ⟨j, α j, (literal_padDense hi hj _).1 h, by simp [hj]⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun j => a.getD j false, fun i hi => ?_⟩
    obtain ⟨j, b, hj, hb⟩ := ha _ (List.getElem_mem hi)
    have hj' : j < w.length / 2 := (List.getElem?_eq_some_iff.1 hj).1.trans_le
      (decodeCNF_clause_length_le w _ (List.getElem_mem hi))
    exact ⟨j, lt_max_of_lt_left hj', (literal_padDense hi hj' _).2 (by simp [hj, hb])⟩

/-- **SAT reduces to CONNECTED DOMINATING SET on planar graphs of maximum degree 4.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT2], comment, as corrected by
Johnson (1984). -/
public theorem satDec_polyManyOneRed_connectedDominatingSetPlanarMaxDegreeFour :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec connectedDominatingSetPlanarMaxDegreeFourDec := by
  refine (CookLevin.Hardness.denseSatDec_npHard _ SatVerifier.Machine.satDec_mem_NP).trans
    ⟨fun w => bitEncode (emit (w, padDense w)), ?_, fun w => ?_⟩
  · exact ((PolyRaw.id.pair (.of_bits isPolyTime_padDense)).comp raw_emit).isPolyTime.comp
      KeyTheorems.PHCollapse.polyEncode
  · classical
    rw [Bool.eq_iff_iff, DenseSAT.denseSatDec, decide_eq_true_eq, ← feasible_emit_iff,
      connectedDominatingSetPlanarMaxDegreeFourDec, bitDecode_bitEncode]
    simp [show WellFormed (emit (w, padDense w)) from wellFormed_inst (by omega)]

end MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetPlanarMaxDegreeFour
