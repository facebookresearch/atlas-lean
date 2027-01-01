/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MaxCutUnitDiskGraphsDecision
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaxCutDefs
import CSLibExt.Complexity.NPComplete.MaxCutUnitDiskGraphsDefs
import CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThreeDefs
import CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.Color
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

/-!
# MAX CUT is NP-hard on unit disk graphs

This module proves that SAT has a polynomial-time many-one reduction to MAX CUT on unit disk graphs
given with an intersection model.

## Main results

* `satDec_polyManyOneRed_maxCutUnitDiskGraphs`: SAT reduces in polynomial time to MAX CUT on unit
  disk graphs.
-/

-- The unit disk layout of a graph of maximum degree 3, used by the reduction from SIMPLE MAX CUT
-- on graphs of maximum degree 3 to MAX CUT on unit disk graphs.
--
-- Vertex `v` of the source graph is the point `(12 v + 6, 0)`. The edges at `v` leave it, in the
-- order of the edge list, through the ports `0`, `1`, `2`: port `1` straight up from `v`, ports `0`
-- and `2` after a stub of three unit steps to the left or right, so that the edge leaves `v` along
-- the column `12 v + 3 p + 3`. Edge `e` climbs both of its columns up to height `3 e + 7` and joins
-- them along the horizontal track at height `3 e + 7 + 1/2`. A column that passes through a lower
-- track crosses it; every crossing carries four apex points, one at each of the four pairs of
-- adjacent points of the two paths. Coordinates are stored as natural numbers in tenths.

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs.Internal

open Cslib.Complexity.Karp (edgeGraph)

-- Ports and columns

-- Endpoint `σ` of edge `e` (`false`: the first one, `true`: the second one).
private def ep (E : List (ℕ × ℕ)) (e : ℕ) (σ : Bool) : ℕ :=
  cond σ (E.getD e (0, 0)).2 (E.getD e (0, 0)).1

-- The edge `p` is at vertex `x`.
private def atV (x : ℕ) (p : ℕ × ℕ) : Bool :=
  p.1 == x || p.2 == x

-- The port of vertex `x` used by edge `e`: the number of earlier edges at `x`.
private def port (E : List (ℕ × ℕ)) (e x : ℕ) : ℕ :=
  (E.take e).countP (atV x)

-- The port used by endpoint `σ` of edge `e`.
private def pe (E : List (ℕ × ℕ)) (e : ℕ) (σ : Bool) : ℕ :=
  port E e (ep E e σ)

-- The column along which endpoint `σ` of edge `e` leaves its vertex.
private def col (E : List (ℕ × ℕ)) (e : ℕ) (σ : Bool) : ℕ :=
  12 * ep E e σ + 3 * pe E e σ + 3

-- The height of the top point of the columns of edge `e`; its track lies half a unit above.
private def hgt (e : ℕ) : ℕ :=
  3 * e + 7

-- The number of stub points of a port: none for port `1`, three otherwise.
private def stubLen (p : ℕ) : ℕ :=
  if p = 1 then 0 else 3

-- The smaller and the larger column of edge `e`, and the number of points of its track.
private def lo (E : List (ℕ × ℕ)) (e : ℕ) : ℕ :=
  min (col E e false) (col E e true)

private def hi (E : List (ℕ × ℕ)) (e : ℕ) : ℕ :=
  max (col E e false) (col E e true)

private def len (E : List (ℕ × ℕ)) (e : ℕ) : ℕ :=
  hi E e - lo E e

-- The endpoint of edge `e` with the smaller column.
private def sa (E : List (ℕ × ℕ)) (e : ℕ) : Bool :=
  decide (col E e true < col E e false)

-- The number of points of the leg of endpoint `σ` of edge `e`: its stub, then its column.
private def legLen (E : List (ℕ × ℕ)) (e : ℕ) (σ : Bool) : ℕ :=
  hgt e + stubLen (pe E e σ)

-- The column of endpoint `σ` of edge `f` crosses the track of edge `e`.
private def Cross (E : List (ℕ × ℕ)) (e f : ℕ) (σ : Bool) : Prop :=
  e < f ∧ f < E.length ∧ lo E e < col E f σ ∧ col E f σ < hi E e

private instance instDecidableCross (E : List (ℕ × ℕ)) (e f : ℕ) (σ : Bool) :
    Decidable (Cross E e f σ) := by
  unfold Cross
  infer_instance

-- Points

-- The points of the layout: the source vertices, the legs and tracks of the edges, the apexes of
-- the crossings, and parked points for the unused positions.
private inductive Lab
  | vtx (v : ℕ)
  | leg (e : ℕ) (σ : Bool) (k : ℕ)
  | trk (e : ℕ) (j : ℕ)
  | apex (e f : ℕ) (σ : Bool) (q : ℕ)
  | park (i : ℕ)
  deriving DecidableEq

-- The points that belong to the layout.
private def Valid (n : ℕ) (E : List (ℕ × ℕ)) : Lab → Prop
  | .vtx v => v < n
  | .leg e σ k => e < E.length ∧ k < legLen E e σ
  | .trk e j => e < E.length ∧ j < len E e
  | .apex e f σ q => Cross E e f σ ∧ q < 4
  | .park _ => False

private instance instDecidableValid (n : ℕ) (E : List (ℕ × ℕ)) (ℓ : Lab) :
    Decidable (Valid n E ℓ) := by
  cases ℓ <;> unfold Valid <;> infer_instance

-- The coordinates of a point, in tenths.
private def coord (n : ℕ) (E : List (ℕ × ℕ)) : Lab → ℕ × ℕ
  | .vtx v => (120 * v + 60, 0)
  | .leg e σ k =>
    if k < stubLen (pe E e σ) then
      (if pe E e σ = 0 then 120 * ep E e σ + 50 - 10 * k else 120 * ep E e σ + 70 + 10 * k, 0)
    else (10 * col E e σ, 10 * (k + 1 - stubLen (pe E e σ)))
  | .trk e j => (10 * lo E e + 10 * j + 5, 10 * hgt e + 5)
  | .apex e f σ q => (10 * col E f σ + 12 * (q % 2) - 6, 10 * hgt e + 12 * (q / 2) - 1)
  | .park i => (120 * n + 200 + 20 * i, 0)

-- Two points at distance at most `1`.
private def Adj (n : ℕ) (E : List (ℕ × ℕ)) (a b : Lab) : Prop :=
  (((coord n E a).1 : ℤ) - (coord n E b).1) ^ 2 + (((coord n E a).2 : ℤ) - (coord n E b).2) ^ 2
    ≤ 100

-- The intended adjacencies

-- The track point of edge `e` just left (`a = 0`) or right (`a = 1`) of the column `c`.
private def trkAt (E : List (ℕ × ℕ)) (e c a : ℕ) : ℕ :=
  c - lo E e - 1 + a

-- The leg point of endpoint `σ` of edge `f` at height `y` (at least `1`).
private def legAt (E : List (ℕ × ℕ)) (f : ℕ) (σ : Bool) (y : ℕ) : ℕ :=
  y + stubLen (pe E f σ) - 1

-- The pairs of points that are meant to be adjacent: consecutive points of a path, and the three
-- sides of each of the four triangles of a crossing.
private inductive Near (n : ℕ) (E : List (ℕ × ℕ)) : Lab → Lab → Prop
  | vtx_leg (e : ℕ) (σ : Bool) (he : e < E.length) : Near n E (.vtx (ep E e σ)) (.leg e σ 0)
  | leg_leg (e : ℕ) (σ : Bool) (k : ℕ) (he : e < E.length) (hk : k + 1 < legLen E e σ) :
      Near n E (.leg e σ k) (.leg e σ (k + 1))
  | leg_trk_lo (e : ℕ) (he : e < E.length) :
      Near n E (.leg e (sa E e) (legLen E e (sa E e) - 1)) (.trk e 0)
  | leg_trk_hi (e : ℕ) (he : e < E.length) :
      Near n E (.leg e (!sa E e) (legLen E e (!sa E e) - 1)) (.trk e (len E e - 1))
  | trk_trk (e j : ℕ) (he : e < E.length) (hj : j + 1 < len E e) :
      Near n E (.trk e j) (.trk e (j + 1))
  | apex_trk (e f : ℕ) (σ : Bool) (q : ℕ) (hc : Cross E e f σ) (hq : q < 4) :
      Near n E (.apex e f σ q) (.trk e (trkAt E e (col E f σ) (q % 2)))
  | apex_leg (e f : ℕ) (σ : Bool) (q : ℕ) (hc : Cross E e f σ) (hq : q < 4) :
      Near n E (.apex e f σ q) (.leg f σ (legAt E f σ (hgt e + q / 2)))
  | trk_leg (e f : ℕ) (σ : Bool) (q : ℕ) (hc : Cross E e f σ) (hq : q < 4) :
      Near n E (.trk e (trkAt E e (col E f σ) (q % 2))) (.leg f σ (legAt E f σ (hgt e + q / 2)))

-- The source graph

-- The conditions on the source graph used by the layout: a simple edge list on `n` vertices in
-- which every vertex lies on at most three edges.
private structure Src (n : ℕ) (E : List (ℕ × ℕ)) : Prop where
  nodup : E.Nodup
  bound : ∀ p ∈ E, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 ∧ (p.2, p.1) ∉ E
  port_le : ∀ e < E.length, ∀ σ, pe E e σ ≤ 2

-- Facts about ports and columns

section Facts

variable {n : ℕ} {E : List (ℕ × ℕ)}

private theorem ep_mem {e : ℕ} (he : e < E.length) (σ : Bool) :
    ep E e σ = (cond σ E[e].2 E[e].1) := by
  simp [ep, List.getElem?_eq_getElem he]

private theorem Src.ep_lt (hs : Src n E) {e : ℕ} (he : e < E.length) (σ : Bool) : ep E e σ < n := by
  have h := hs.bound _ (List.getElem_mem he)
  rw [ep_mem he]
  cases σ
  · exact h.1
  · exact h.2.1

private theorem Src.ep_ne (hs : Src n E) {e : ℕ} (he : e < E.length) :
    ep E e false ≠ ep E e true := by
  have h := hs.bound _ (List.getElem_mem he)
  rw [ep_mem he, ep_mem he]
  exact h.2.2.1

private theorem atV_ep {e : ℕ} (he : e < E.length) (σ : Bool) : atV (ep E e σ) E[e] = true := by
  rw [ep_mem he]
  cases σ <;> simp [atV]

-- A later edge at the same vertex uses a larger port.
private theorem port_lt_of_lt {e f x : ℕ} (hef : e < f) (hf : f ≤ E.length)
    (hx : atV x (E[e]'(by omega)) = true) :
    port E e x < port E f x := by
  have he : e < E.length := by omega
  have h1 : port E (e + 1) x = port E e x + 1 := by
    rw [port, port, List.take_add_one, List.countP_append, List.getElem?_eq_getElem he]
    simp [hx]
  have h2 : port E (e + 1) x ≤ port E f x :=
    (List.take_sublist_take_left (by omega)).countP_le
  omega

private theorem pe_lt_of_lt {e f : ℕ} {σ τ : Bool} (hef : e < f) (hf : f < E.length)
    (hx : ep E e σ = ep E f τ) : pe E e σ < pe E f τ := by
  unfold pe
  rw [hx]
  exact port_lt_of_lt hef hf.le (hx ▸ atV_ep (by omega) σ)

private theorem Src.pe_le (hs : Src n E) {e : ℕ} (he : e < E.length) (σ : Bool) : pe E e σ ≤ 2 :=
  hs.port_le e he σ

private theorem col_mod (e : ℕ) (σ : Bool) : col E e σ % 3 = 0 := by
  unfold col
  omega

-- Columns are distinct: different endpoints of edges leave along different columns.
private theorem Src.col_inj (hs : Src n E) {e f : ℕ} {σ τ : Bool} (he : e < E.length)
    (hf : f < E.length) (h : col E e σ = col E f τ) : e = f ∧ σ = τ := by
  have hpe := hs.pe_le he σ
  have hpf := hs.pe_le hf τ
  unfold col at h
  have hx : ep E e σ = ep E f τ := by omega
  have hp : pe E e σ = pe E f τ := by omega
  have hef : e = f := by
    rcases lt_trichotomy e f with h' | h' | h'
    · exact absurd hp (pe_lt_of_lt h' hf hx).ne
    · exact h'
    · exact absurd hp (pe_lt_of_lt h' he hx.symm).ne'
  subst hef
  refine ⟨rfl, ?_⟩
  by_contra hne
  have hne' := hs.ep_ne he
  cases σ <;> cases τ <;> simp_all

private theorem Src.col_ne (hs : Src n E) {e : ℕ} (he : e < E.length) :
    col E e false ≠ col E e true :=
  fun h => absurd (hs.col_inj he he h).2 (by decide)

private theorem Src.lo_lt_hi (hs : Src n E) {e : ℕ} (he : e < E.length) : lo E e + 3 ≤ hi E e := by
  have h := hs.col_ne he
  have h0 := col_mod (E := E) e false
  have h1 := col_mod (E := E) e true
  unfold lo hi
  omega

private theorem col_sa (e : ℕ) : col E e (sa E e) = lo E e := by
  unfold sa lo
  by_cases h : col E e true < col E e false <;> simp [h] <;> omega

private theorem col_not_sa (e : ℕ) : col E e (!sa E e) = hi E e := by
  unfold sa hi
  by_cases h : col E e true < col E e false <;> simp [h] <;> omega

private theorem lo_le_col (e : ℕ) (σ : Bool) : lo E e ≤ col E e σ := by
  unfold lo
  cases σ <;> omega

private theorem col_le_hi (e : ℕ) (σ : Bool) : col E e σ ≤ hi E e := by
  unfold hi
  cases σ <;> omega

-- The column of an endpoint lies within three units of its vertex.
private theorem Src.col_bounds (hs : Src n E) {e : ℕ} (he : e < E.length) (σ : Bool) :
    12 * ep E e σ + 3 ≤ col E e σ ∧ col E e σ ≤ 12 * ep E e σ + 9 := by
  have := hs.pe_le he σ
  unfold col
  omega

-- Every path has an odd number of edges: the two legs and the track have an even number of
-- points in total.
private theorem Src.even_points (hs : Src n E) {e : ℕ} (he : e < E.length) :
    (legLen E e false + legLen E e true + len E e) % 2 = 0 := by
  have h0 := hs.pe_le he false
  have h1 := hs.pe_le he true
  unfold legLen len hi lo col stubLen
  split_ifs <;> omega

end Facts

end MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs.Internal

-- The geometry of the unit disk layout: two points of the layout are at distance at most `1`
-- exactly when they are meant to be adjacent (`Near`).

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs.Internal

variable {n : ℕ} {E : List (ℕ × ℕ)}

-- Squared distances

-- Points at distance at most `1` differ by at most one unit in each coordinate.
private theorem sq_bounds {A B C D : ℕ} (h : ((A : ℤ) - B) ^ 2 + ((C : ℤ) - D) ^ 2 ≤ 100) :
    A ≤ B + 10 ∧ B ≤ A + 10 ∧ C ≤ D + 10 ∧ D ≤ C + 10 := by
  have h1 : ((A : ℤ) - B) ^ 2 ≤ 100 := by nlinarith [sq_nonneg ((C : ℤ) - D)]
  have h2 : ((C : ℤ) - D) ^ 2 ≤ 100 := by nlinarith [sq_nonneg ((A : ℤ) - B)]
  have a1 : (A : ℤ) - B ≤ 10 := by nlinarith
  have a2 : -10 ≤ (A : ℤ) - B := by nlinarith
  have a3 : (C : ℤ) - D ≤ 10 := by nlinarith
  have a4 : -10 ≤ (C : ℤ) - D := by nlinarith
  omega

-- A full unit apart in one coordinate forces equality in the other.
private theorem sq_ten {A B C D : ℕ} (h : ((A : ℤ) - B) ^ 2 + ((C : ℤ) - D) ^ 2 ≤ 100)
    (hc : C = D + 10 ∨ D = C + 10) : A = B := by
  have hc' : ((C : ℤ) - D) ^ 2 = 100 := by rcases hc with hc | hc <;> (rw [hc]; push_cast; ring)
  have h0 : ((A : ℤ) - B) ^ 2 ≤ 0 := by linarith
  have : (A : ℤ) - B = 0 := by nlinarith [sq_nonneg ((A : ℤ) - B)]
  omega

-- Six tenths apart in one coordinate leaves at most eight tenths in the other.
private theorem sq_six {A B C D : ℕ} (h : ((A : ℤ) - B) ^ 2 + ((C : ℤ) - D) ^ 2 ≤ 100)
    (ha : A = B + 6 ∨ B = A + 6) : C ≤ D + 8 ∧ D ≤ C + 8 := by
  have ha' : ((A : ℤ) - B) ^ 2 = 36 := by rcases ha with ha | ha <;> (rw [ha]; push_cast; ring)
  have h0 : ((C : ℤ) - D) ^ 2 ≤ 64 := by linarith
  have a1 : (C : ℤ) - D ≤ 8 := by nlinarith
  have a2 : -8 ≤ (C : ℤ) - D := by nlinarith
  omega

private theorem adj_symm {a b : Lab} (h : Adj n E a b) : Adj n E b a := by
  unfold Adj at h ⊢
  nlinarith [h]

-- Coordinates of the points

-- A leg point lies on the stub, to the left or to the right of the vertex, or on the column.
private theorem coord_leg_cases (hs : Src n E) {e : ℕ} (he : e < E.length) (σ : Bool) (k : ℕ) :
    (pe E e σ = 0 ∧ k < 3 ∧ coord n E (.leg e σ k) = (120 * ep E e σ + 50 - 10 * k, 0)) ∨
    (pe E e σ = 2 ∧ k < 3 ∧ coord n E (.leg e σ k) = (120 * ep E e σ + 70 + 10 * k, 0)) ∨
    (stubLen (pe E e σ) ≤ k ∧
      coord n E (.leg e σ k) = (10 * col E e σ, 10 * (k + 1 - stubLen (pe E e σ)))) := by
  have hp := hs.pe_le he σ
  simp only [coord]
  by_cases hk : k < stubLen (pe E e σ)
  · have hp1 : pe E e σ ≠ 1 := by
      intro h1
      simp [stubLen, h1] at hk
    have hk3 : k < 3 := by simpa [stubLen, hp1] using hk
    rw [ite_eq_left hk]
    by_cases h0 : pe E e σ = 0
    · exact Or.inl ⟨h0, hk3, by rw [ite_eq_left h0]⟩
    · exact Or.inr (Or.inl ⟨by omega, hk3, by rw [ite_eq_right h0]⟩)
  · exact Or.inr (Or.inr ⟨by omega, by rw [ite_eq_right hk]⟩)

private theorem stubLen_le (p : ℕ) : stubLen p ≤ 3 := by
  by_cases hp : p = 1 <;> simp [stubLen, hp]

private theorem stubLen_eq_three {p : ℕ} (hp : p ≠ 1) : stubLen p = 3 := by
  simp [stubLen, hp]

private theorem stubLen_eq_zero : stubLen 1 = 0 := rfl

private theorem adj_six_y {a b : Lab} (h : Adj n E a b)
    (hc : (coord n E a).2 = (coord n E b).2 + 6 ∨ (coord n E b).2 = (coord n E a).2 + 6) :
    (coord n E a).1 ≤ (coord n E b).1 + 8 ∧ (coord n E b).1 ≤ (coord n E a).1 + 8 := by
  have h' : (((coord n E a).2 : ℤ) - (coord n E b).2) ^ 2 +
      (((coord n E a).1 : ℤ) - (coord n E b).1) ^ 2 ≤ 100 := by
    unfold Adj at h
    linarith
  exact sq_six h' hc

private theorem col_eq (e : ℕ) (σ : Bool) : col E e σ = 12 * ep E e σ + 3 * pe E e σ + 3 := rfl

private theorem legLen_eq (e : ℕ) (σ : Bool) : legLen E e σ = hgt e + stubLen (pe E e σ) := rfl

-- Either endpoint is the one with the smaller column or the other one.
private theorem sa_cases (e : ℕ) (σ : Bool) : σ = sa E e ∨ σ = !sa E e := by
  cases σ <;> cases sa E e <;> simp

-- Classification of the close pairs

private theorem near_vtx_vtx {v w : ℕ} (hne : v ≠ w) (h : Adj n E (.vtx v) (.vtx w)) : False := by
  obtain ⟨h1, h2, -, -⟩ := sq_bounds h
  simp only [coord] at h1 h2
  omega

private theorem near_vtx_leg (hs : Src n E) {v e : ℕ} {σ : Bool} {k : ℕ} (he : e < E.length)
    (h : Adj n E (.vtx v) (.leg e σ k)) : Near n E (.vtx v) (.leg e σ k) := by
  have hp := hs.pe_le he σ
  obtain ⟨h1, h2, h3, h4⟩ := sq_bounds h
  rcases coord_leg_cases hs he σ k with ⟨h0, hk3, hc⟩ | ⟨h0, hk3, hc⟩ | ⟨hst, hc⟩
  · rw [hc] at h1 h2
    simp only [coord] at h1 h2
    obtain rfl : v = ep E e σ := by omega
    obtain rfl : k = 0 := by omega
    exact Near.vtx_leg e σ he
  · rw [hc] at h1 h2
    simp only [coord] at h1 h2
    obtain rfl : v = ep E e σ := by omega
    obtain rfl : k = 0 := by omega
    exact Near.vtx_leg e σ he
  · have hy : (coord n E (.leg e σ k)).2 = (coord n E (.vtx v)).2 + 10 := by
      rw [hc] at h3 h4 ⊢
      simp only [coord] at h3 h4 ⊢
      omega
    have hx := sq_ten h (Or.inr hy)
    rw [hc] at hx hy
    simp only [coord] at hx hy
    rw [col_eq] at hx
    have hp1 : pe E e σ = 1 := by omega
    obtain rfl : v = ep E e σ := by omega
    rw [hp1, stubLen_eq_zero] at hy
    obtain rfl : k = 0 := by omega
    exact Near.vtx_leg e σ he

private theorem near_vtx_trk {v e j : ℕ} (h : Adj n E (.vtx v) (.trk e j)) : False := by
  obtain ⟨-, -, -, h4⟩ := sq_bounds h
  simp only [coord, hgt] at h4
  omega

private theorem near_vtx_apex {v e f : ℕ} {σ : Bool} {q : ℕ}
    (h : Adj n E (.vtx v) (.apex e f σ q)) : False := by
  obtain ⟨-, -, -, h4⟩ := sq_bounds h
  simp only [coord, hgt] at h4
  omega

-- Two close leg points are consecutive points of the same leg.
private theorem near_leg_leg (hs : Src n E) {e f : ℕ} {σ τ : Bool} {k l : ℕ} (he : e < E.length)
    (hf : f < E.length) (hk : k < legLen E e σ) (hl : l < legLen E f τ)
    (hne : Lab.leg e σ k ≠ Lab.leg f τ l) (h : Adj n E (.leg e σ k) (.leg f τ l)) :
    Near n E (.leg e σ k) (.leg f τ l) ∨ Near n E (.leg f τ l) (.leg e σ k) := by
  have hpe := hs.pe_le he σ
  have hpf := hs.pe_le hf τ
  have hce := col_eq (E := E) e σ
  have hcf := col_eq (E := E) f τ
  have hme := col_mod (E := E) e σ
  have hmf := col_mod (E := E) f τ
  have hLe := legLen_eq (E := E) e σ
  have hLf := legLen_eq (E := E) f τ
  have hse := stubLen_le (pe E e σ)
  have hsf := stubLen_le (pe E f τ)
  -- First reduce to points of the same leg, `|k - l| = 1`.
  suffices hsame : e = f ∧ σ = τ ∧ (l = k + 1 ∨ k = l + 1) by
    obtain ⟨rfl, rfl, hkl | hkl⟩ := hsame
    · subst hkl
      exact Or.inl (Near.leg_leg e σ k he hl)
    · subst hkl
      exact Or.inr (Near.leg_leg e σ l he hk)
  -- Equal columns and equal ports at the same vertex give the same leg.
  have same_of_col : col E e σ = col E f τ → e = f ∧ σ = τ := hs.col_inj he hf
  obtain ⟨h1, h2, h3, h4⟩ := sq_bounds h
  rcases coord_leg_cases hs he σ k with ⟨h0, hk3, hc⟩ | ⟨h0, hk3, hc⟩ | ⟨hst, hc⟩ <;>
    rcases coord_leg_cases hs hf τ l with ⟨h0', hl3, hc'⟩ | ⟨h0', hl3, hc'⟩ | ⟨hst', hc'⟩
  · rw [hc, hc'] at h1 h2
    simp only at h1 h2
    obtain ⟨rfl, rfl⟩ := same_of_col (by omega)
    refine ⟨rfl, rfl, ?_⟩
    have : k ≠ l := fun hkl => hne (by rw [hkl])
    omega
  · rw [hc, hc'] at h1 h2
    simp only at h1 h2
    omega
  · have hy : (coord n E (.leg f τ l)).2 = (coord n E (.leg e σ k)).2 + 10 := by
      rw [hc, hc'] at h3 h4 ⊢
      simp only at h3 h4 ⊢
      omega
    have hx := sq_ten h (Or.inr hy)
    rw [hc, hc'] at hx hy
    simp only at hx hy
    obtain ⟨rfl, rfl⟩ := same_of_col (by omega)
    rw [h0, stubLen_eq_three (by omega)] at hy
    exact ⟨rfl, rfl, by omega⟩
  · rw [hc, hc'] at h1 h2
    simp only at h1 h2
    omega
  · rw [hc, hc'] at h1 h2
    simp only at h1 h2
    obtain ⟨rfl, rfl⟩ := same_of_col (by omega)
    refine ⟨rfl, rfl, ?_⟩
    have : k ≠ l := fun hkl => hne (by rw [hkl])
    omega
  · have hy : (coord n E (.leg f τ l)).2 = (coord n E (.leg e σ k)).2 + 10 := by
      rw [hc, hc'] at h3 h4 ⊢
      simp only at h3 h4 ⊢
      omega
    have hx := sq_ten h (Or.inr hy)
    rw [hc, hc'] at hx hy
    simp only at hx hy
    obtain ⟨rfl, rfl⟩ := same_of_col (by omega)
    rw [h0, stubLen_eq_three (by omega)] at hy
    exact ⟨rfl, rfl, by omega⟩
  · have hy : (coord n E (.leg e σ k)).2 = (coord n E (.leg f τ l)).2 + 10 := by
      rw [hc, hc'] at h3 h4 ⊢
      simp only at h3 h4 ⊢
      omega
    have hx := sq_ten h (Or.inl hy)
    rw [hc, hc'] at hx hy
    simp only at hx hy
    obtain ⟨rfl, rfl⟩ := same_of_col (by omega)
    rw [h0', stubLen_eq_three (by omega)] at hy
    exact ⟨rfl, rfl, by omega⟩
  · have hy : (coord n E (.leg e σ k)).2 = (coord n E (.leg f τ l)).2 + 10 := by
      rw [hc, hc'] at h3 h4 ⊢
      simp only at h3 h4 ⊢
      omega
    have hx := sq_ten h (Or.inl hy)
    rw [hc, hc'] at hx hy
    simp only at hx hy
    obtain ⟨rfl, rfl⟩ := same_of_col (by omega)
    rw [h0', stubLen_eq_three (by omega)] at hy
    exact ⟨rfl, rfl, by omega⟩
  · rw [hc, hc'] at h1 h2 h3 h4
    simp only at h1 h2 h3 h4
    obtain ⟨rfl, rfl⟩ := same_of_col (by omega)
    refine ⟨rfl, rfl, ?_⟩
    have : k ≠ l := fun hkl => hne (by rw [hkl])
    omega

-- A leg point close to a track point is the top of a leg of the same edge next to the end of
-- its track, or a point of a column that crosses the track.
private theorem near_leg_trk (hs : Src n E) {e f : ℕ} {σ : Bool} {k j : ℕ} (he : e < E.length)
    (hf : f < E.length) (hk : k < legLen E e σ) (hj : j < len E f)
    (h : Adj n E (.leg e σ k) (.trk f j)) :
    Near n E (.leg e σ k) (.trk f j) ∨ Near n E (.trk f j) (.leg e σ k) := by
  have hpe := hs.pe_le he σ
  have hce := col_eq (E := E) e σ
  have hme := col_mod (E := E) e σ
  have hLe := legLen_eq (E := E) e σ
  have hse := stubLen_le (pe E e σ)
  have hlh := hs.lo_lt_hi hf
  obtain ⟨h1, h2, h3, h4⟩ := sq_bounds h
  rcases coord_leg_cases hs he σ k with ⟨h0, hk3, hc⟩ | ⟨h0, hk3, hc⟩ | ⟨hst, hc⟩
  · rw [hc] at h4
    simp only [coord, hgt] at h4
    omega
  · rw [hc] at h4
    simp only [coord, hgt] at h4
    omega
  · rw [hc] at h1 h2 h3 h4
    simp only [coord] at h1 h2 h3 h4
    rw [legLen_eq, hgt] at hk
    rcases lt_trichotomy e f with hef | rfl | hef
    · exfalso
      unfold hgt at h3 h4
      omega
    · left
      unfold hgt at h3 h4
      have hy : k = legLen E e σ - 1 := by rw [legLen_eq, hgt]; omega
      rcases sa_cases (E := E) e σ with rfl | rfl
      · have hcl := col_sa (E := E) e
        obtain rfl : j = 0 := by omega
        rw [hy]
        exact Near.leg_trk_lo e he
      · have hch := col_not_sa (E := E) e
        have hj0 : j = len E e - 1 := by unfold len at hj ⊢; omega
        rw [hy, hj0]
        exact Near.leg_trk_hi e he
    · right
      have hlo : lo E f < col E e σ := by
        have h' := lo_le_col (E := E) f (sa E f)
        rw [col_sa] at h'
        refine lt_of_le_of_ne (by omega) fun h'' => ?_
        rw [← col_sa] at h''
        exact hef.ne (hs.col_inj hf he h'').1
      have hhi : col E e σ < hi E f := by
        refine lt_of_le_of_ne (by unfold len at hj; omega) fun h'' => ?_
        rw [← col_not_sa] at h''
        exact hef.ne' (hs.col_inj he hf h'').1
      have hcr : Cross E f e σ := ⟨hef, he, hlo, hhi⟩
      unfold hgt at h3 h4
      obtain ⟨q, hq, hjq, hkq⟩ : ∃ q, q < 4 ∧ j = trkAt E f (col E e σ) (q % 2) ∧
          k = legAt E e σ (hgt f + q / 2) := by
        refine ⟨(j + 1 + lo E f - col E e σ) + 2 * (k + 1 - stubLen (pe E e σ) - hgt f),
          ?_, ?_, ?_⟩ <;> simp only [trkAt, legAt, hgt] <;> omega
      rw [hjq, hkq]
      exact Near.trk_leg f e σ q hcr hq

-- A leg point close to an apex is the point of the crossing column next to it.
private theorem near_leg_apex (hs : Src n E) {f e g : ℕ} {σ τ : Bool} {k q : ℕ}
    (hf : f < E.length) (hc : Cross E e g τ) (hq : q < 4)
    (h : Adj n E (.leg f σ k) (.apex e g τ q)) : Near n E (.apex e g τ q) (.leg f σ k) := by
  obtain ⟨heg, hg, hlo, hhi⟩ := hc
  have hpf := hs.pe_le hf σ
  have hmf := col_mod (E := E) f σ
  have hmg := col_mod (E := E) g τ
  have hLf := legLen_eq (E := E) f σ
  have hsf := stubLen_le (pe E f σ)
  have hcg := (hs.col_bounds hg τ).1
  obtain ⟨h1, h2, h3, h4⟩ := sq_bounds h
  rcases coord_leg_cases hs hf σ k with ⟨h0, hk3, hc⟩ | ⟨h0, hk3, hc⟩ | ⟨hst, hc⟩
  · rw [hc] at h4
    simp only [coord, hgt] at h4
    omega
  · rw [hc] at h4
    simp only [coord, hgt] at h4
    omega
  · rw [hc] at h1 h2
    simp only [coord] at h1 h2
    obtain ⟨rfl, rfl⟩ := hs.col_inj (σ := σ) (τ := τ) hf hg (by omega)
    have hx : (coord n E (.leg f σ k)).1 = (coord n E (.apex e f σ q)).1 + 6 ∨
        (coord n E (.apex e f σ q)).1 = (coord n E (.leg f σ k)).1 + 6 := by
      rw [hc]
      simp only [coord]
      omega
    obtain ⟨h5, h6⟩ := sq_six h hx
    rw [hc] at h5 h6
    simp only [coord] at h5 h6
    have hkq : k = legAt E f σ (hgt e + q / 2) := by unfold legAt; unfold hgt at h5 h6 ⊢; omega
    rw [hkq]
    exact Near.apex_leg e f σ q ⟨heg, hg, hlo, hhi⟩ hq

-- Two close track points are consecutive points of the same track.
private theorem near_trk_trk {e f j l : ℕ} (he : e < E.length) (hj : j < len E e)
    (hl : l < len E f) (hne : Lab.trk e j ≠ Lab.trk f l) (h : Adj n E (.trk e j) (.trk f l)) :
    Near n E (.trk e j) (.trk f l) ∨ Near n E (.trk f l) (.trk e j) := by
  obtain ⟨h1, h2, h3, h4⟩ := sq_bounds h
  simp only [coord, hgt] at h1 h2 h3 h4
  obtain rfl : e = f := by omega
  have : j ≠ l := fun hjl => hne (by rw [hjl])
  rcases Nat.lt_or_gt_of_ne this with hjl | hjl
  · obtain rfl : l = j + 1 := by omega
    exact Or.inl (Near.trk_trk e j he hl)
  · obtain rfl : j = l + 1 := by omega
    exact Or.inr (Near.trk_trk e l he hj)

-- A track point close to an apex is the point of the crossed track next to it.
private theorem near_trk_apex (hs : Src n E) {f j e g : ℕ} {τ : Bool} {q : ℕ}
    (hc : Cross E e g τ) (hq : q < 4) (h : Adj n E (.trk f j) (.apex e g τ q)) :
    Near n E (.apex e g τ q) (.trk f j) := by
  have hcg := (hs.col_bounds hc.2.1 τ).1
  have hlo := hc.2.2.1
  obtain ⟨h1, h2, h3, h4⟩ := sq_bounds h
  simp only [coord, hgt] at h3 h4
  obtain rfl : f = e := by omega
  have hy : (coord n E (.trk f j)).2 = (coord n E (.apex f g τ q)).2 + 6 ∨
      (coord n E (.apex f g τ q)).2 = (coord n E (.trk f j)).2 + 6 := by
    simp only [coord, hgt]
    omega
  obtain ⟨h5, h6⟩ := adj_six_y h hy
  simp only [coord] at h5 h6
  have hjq : j = trkAt E f (col E g τ) (q % 2) := by unfold trkAt; omega
  rw [hjq]
  exact Near.apex_trk f g τ q hc hq

-- Two apexes are never close.
private theorem near_apex_apex (hs : Src n E) {e f e' f' : ℕ} {σ σ' : Bool} {q q' : ℕ}
    (hc : Cross E e f σ) (hq : q < 4) (hc' : Cross E e' f' σ') (hq' : q' < 4)
    (hne : Lab.apex e f σ q ≠ Lab.apex e' f' σ' q')
    (h : Adj n E (.apex e f σ q) (.apex e' f' σ' q')) : False := by
  have hm := col_mod (E := E) f σ
  have hm' := col_mod (E := E) f' σ'
  have hcb := (hs.col_bounds hc.2.1 σ).1
  have hcb' := (hs.col_bounds hc'.2.1 σ').1
  obtain ⟨h1, h2, h3, h4⟩ := sq_bounds h
  simp only [coord, hgt] at h1 h2 h3 h4
  obtain rfl : e = e' := by omega
  obtain ⟨rfl, rfl⟩ := hs.col_inj (σ := σ) (τ := σ') hc.2.1 hc'.2.1 (by omega)
  obtain rfl : q = q' := by omega
  exact hne rfl

-- Every close pair is meant to be adjacent

private theorem near_of_adj (hs : Src n E) {a b : Lab} (ha : Valid n E a) (hb : Valid n E b)
    (hab : a ≠ b) (h : Adj n E a b) : Near n E a b ∨ Near n E b a := by
  cases a with
  | vtx v =>
    cases b with
    | vtx w => exact (near_vtx_vtx (fun h' => hab (by rw [h'])) h).elim
    | leg f τ l => exact Or.inl (near_vtx_leg hs hb.1 h)
    | trk f l => exact (near_vtx_trk h).elim
    | apex e f σ q => exact (near_vtx_apex h).elim
    | park i => exact hb.elim
  | leg e σ k =>
    cases b with
    | vtx w => exact Or.inr (near_vtx_leg hs ha.1 (adj_symm h))
    | leg f τ l => exact near_leg_leg hs ha.1 hb.1 ha.2 hb.2 hab h
    | trk f l => exact near_leg_trk hs ha.1 hb.1 ha.2 hb.2 h
    | apex e' f' τ q => exact Or.inr (near_leg_apex hs ha.1 hb.1 hb.2 h)
    | park i => exact hb.elim
  | trk e j =>
    cases b with
    | vtx w => exact (near_vtx_trk (adj_symm h)).elim
    | leg f τ l => exact (near_leg_trk hs hb.1 ha.1 hb.2 ha.2 (adj_symm h)).symm
    | trk f l => exact near_trk_trk ha.1 ha.2 hb.2 hab h
    | apex e' f' τ q => exact Or.inr (near_trk_apex hs hb.1 hb.2 h)
    | park i => exact hb.elim
  | apex e f σ q =>
    cases b with
    | vtx w => exact (near_vtx_apex (adj_symm h)).elim
    | leg f' τ l => exact Or.inl (near_leg_apex hs hb.1 ha.1 ha.2 (adj_symm h))
    | trk f' l => exact Or.inl (near_trk_apex hs ha.1 ha.2 (adj_symm h))
    | apex e' f' σ' q' => exact (near_apex_apex hs ha.1 ha.2 hb.1 hb.2 hab h).elim
    | park i => exact hb.elim
  | park i => exact ha.elim

-- The intended pairs are close

private theorem coord_leg_col {e : ℕ} {σ : Bool} {k : ℕ} (hk : stubLen (pe E e σ) ≤ k) :
    coord n E (.leg e σ k) = (10 * col E e σ, 10 * (k + 1 - stubLen (pe E e σ))) := by
  simp [coord, Nat.not_lt.mpr hk]

private theorem coord_leg_stub {e : ℕ} {σ : Bool} {k : ℕ} (hk : k < stubLen (pe E e σ)) :
    coord n E (.leg e σ k) = (if pe E e σ = 0 then 120 * ep E e σ + 50 - 10 * k
      else 120 * ep E e σ + 70 + 10 * k, 0) := by
  simp [coord, hk]

-- The track point next to a crossing column.
private theorem coord_trkAt {e c a : ℕ} (hc : lo E e < c) :
    coord n E (.trk e (trkAt E e c a)) = (10 * c + 10 * a - 5, 10 * hgt e + 5) := by
  simp only [coord, trkAt, Prod.mk.injEq, and_true]
  omega

-- The leg point at a height of at least `1`.
private theorem coord_legAt {f : ℕ} {σ : Bool} {y : ℕ} (hy : 1 ≤ y) :
    coord n E (.leg f σ (legAt E f σ y)) = (10 * col E f σ, 10 * y) := by
  rw [coord_leg_col (by unfold legAt; omega)]
  simp only [legAt, Prod.mk.injEq, true_and]
  omega

private theorem q_cases {q : ℕ} (hq : q < 4) :
    (q % 2 = 0 ∨ q % 2 = 1) ∧ (q / 2 = 0 ∨ q / 2 = 1) := by
  omega

-- Points meant to be adjacent are at a positive distance of at most `1`.
private theorem near_dist (hs : Src n E) {a b : Lab} (h : Near n E a b) :
    ∃ dx dy : ℤ, ((coord n E a).1 : ℤ) - (coord n E b).1 = dx ∧
      ((coord n E a).2 : ℤ) - (coord n E b).2 = dy ∧ dx ^ 2 + dy ^ 2 ≤ 100 ∧
      0 < dx ^ 2 + dy ^ 2 := by
  cases h with
  | vtx_leg e σ he =>
    have hp := hs.pe_le he σ
    by_cases h1 : pe E e σ = 1
    · rw [coord_leg_col (by simp [h1, stubLen_eq_zero])]
      have hc := col_eq (E := E) e σ
      rw [h1] at hc
      refine ⟨0, -10, ?_, ?_, by norm_num, by norm_num⟩ <;>
        simp only [coord, h1, stubLen_eq_zero] <;> omega
    · rw [coord_leg_stub (by rw [stubLen_eq_three h1]; omega)]
      by_cases h0 : pe E e σ = 0
      · refine ⟨10, 0, ?_, ?_, by norm_num, by norm_num⟩ <;> simp only [coord, h0, ite_true] <;>
          omega
      · refine ⟨-10, 0, ?_, ?_, by norm_num, by norm_num⟩ <;> simp only [coord, h0, ite_false] <;>
          omega
  | leg_leg e σ k he hk =>
    have hp := hs.pe_le he σ
    have hc := col_eq (E := E) e σ
    have hst := stubLen_le (pe E e σ)
    by_cases hk1 : stubLen (pe E e σ) ≤ k
    · rw [coord_leg_col hk1, coord_leg_col (by omega)]
      refine ⟨0, -10, ?_, ?_, by norm_num, by norm_num⟩ <;> simp only <;> omega
    · have h1 : pe E e σ ≠ 1 := fun h1 => by rw [h1, stubLen_eq_zero] at hk1; omega
      have h3 := stubLen_eq_three h1
      rw [coord_leg_stub (by omega)]
      by_cases hk2 : k + 1 < stubLen (pe E e σ)
      · rw [coord_leg_stub hk2]
        by_cases h0 : pe E e σ = 0
        · refine ⟨10, 0, ?_, ?_, by norm_num, by norm_num⟩ <;> simp only [h0, ite_true] <;> omega
        · refine ⟨-10, 0, ?_, ?_, by norm_num, by norm_num⟩ <;> simp only [h0, ite_false] <;> omega
      · rw [coord_leg_col (by omega)]
        refine ⟨0, -10, ?_, ?_, by norm_num, by norm_num⟩
        · by_cases h0 : pe E e σ = 0
          · simp only [h0, ite_true]
            rw [h0] at hc
            omega
          · simp only [h0, ite_false]
            omega
        · simp only
          omega
  | leg_trk_lo e he =>
    have hst := stubLen_le (pe E e (sa E e))
    have hh : 7 ≤ hgt e := by unfold hgt; omega
    rw [coord_leg_col (by rw [legLen_eq, hgt]; omega), col_sa]
    refine ⟨-5, -5, ?_, ?_, by norm_num, by norm_num⟩ <;> simp only [coord, legLen_eq] <;> omega
  | leg_trk_hi e he =>
    have hst := stubLen_le (pe E e (!sa E e))
    have hh : 7 ≤ hgt e := by unfold hgt; omega
    have hlh := hs.lo_lt_hi he
    rw [coord_leg_col (by rw [legLen_eq, hgt]; omega), col_not_sa]
    refine ⟨5, -5, ?_, ?_, by norm_num, by norm_num⟩ <;> simp only [coord, legLen_eq, len] <;> omega
  | trk_trk e j he hj =>
    refine ⟨-10, 0, ?_, ?_, by norm_num, by norm_num⟩ <;> simp only [coord] <;> omega
  | apex_trk e f σ q hc hq =>
    have hcb := (hs.col_bounds hc.2.1 σ).1
    have hh : 7 ≤ hgt e := by unfold hgt; omega
    rw [coord_trkAt hc.2.2.1]
    obtain ⟨ha | ha, hb | hb⟩ := q_cases hq
    · refine ⟨-1, -6, ?_, ?_, by norm_num, by norm_num⟩ <;> simp only [coord, ha, hb] <;> omega
    · refine ⟨-1, 6, ?_, ?_, by norm_num, by norm_num⟩ <;> simp only [coord, ha, hb] <;> omega
    · refine ⟨1, -6, ?_, ?_, by norm_num, by norm_num⟩ <;> simp only [coord, ha, hb] <;> omega
    · refine ⟨1, 6, ?_, ?_, by norm_num, by norm_num⟩ <;> simp only [coord, ha, hb] <;> omega
  | apex_leg e f σ q hc hq =>
    have hcb := (hs.col_bounds hc.2.1 σ).1
    have hh : 7 ≤ hgt e := by unfold hgt; omega
    rw [coord_legAt (by unfold hgt; omega)]
    obtain ⟨ha | ha, hb | hb⟩ := q_cases hq
    · refine ⟨-6, -1, ?_, ?_, by norm_num, by norm_num⟩ <;> simp only [coord, ha, hb] <;> omega
    · refine ⟨-6, 1, ?_, ?_, by norm_num, by norm_num⟩ <;> simp only [coord, ha, hb] <;> omega
    · refine ⟨6, -1, ?_, ?_, by norm_num, by norm_num⟩ <;> simp only [coord, ha, hb] <;> omega
    · refine ⟨6, 1, ?_, ?_, by norm_num, by norm_num⟩ <;> simp only [coord, ha, hb] <;> omega
  | trk_leg e f σ q hc hq =>
    have hcb := (hs.col_bounds hc.2.1 σ).1
    have hh : 7 ≤ hgt e := by unfold hgt; omega
    rw [coord_trkAt hc.2.2.1, coord_legAt (by unfold hgt; omega)]
    obtain ⟨ha | ha, hb | hb⟩ := q_cases hq
    · refine ⟨-5, 5, ?_, ?_, by norm_num, by norm_num⟩ <;> simp only [ha, hb] <;> omega
    · refine ⟨-5, -5, ?_, ?_, by norm_num, by norm_num⟩ <;> simp only [ha, hb] <;> omega
    · refine ⟨5, 5, ?_, ?_, by norm_num, by norm_num⟩ <;> simp only [ha, hb] <;> omega
    · refine ⟨5, -5, ?_, ?_, by norm_num, by norm_num⟩ <;> simp only [ha, hb] <;> omega

private theorem adj_of_near (hs : Src n E) {a b : Lab} (h : Near n E a b) : Adj n E a b := by
  obtain ⟨dx, dy, hx, hy, h1, -⟩ := near_dist hs h
  unfold Adj
  rw [hx, hy]
  exact h1

private theorem coord_ne_of_near (hs : Src n E) {a b : Lab} (h : Near n E a b) :
    coord n E a ≠ coord n E b := by
  obtain ⟨dx, dy, hx, hy, -, h2⟩ := near_dist hs h
  intro heq
  rw [heq, sub_self] at hx hy
  subst hx hy
  norm_num at h2

-- Parked points

-- Every point of the layout lies left of the vertical line `x = 12 n`.
private theorem coord_x_lt (hs : Src n E) {a : Lab} (ha : Valid n E a) :
    (coord n E a).1 < 120 * n := by
  cases a with
  | vtx v =>
    simp only [coord]
    exact (by simp only [Valid] at ha; omega)
  | leg e σ k =>
    obtain ⟨he, hk⟩ := ha
    have hx := hs.ep_lt he σ
    have hb := hs.col_bounds he σ
    rcases coord_leg_cases hs he σ k with ⟨-, hk3, hc⟩ | ⟨-, hk3, hc⟩ | ⟨-, hc⟩ <;> rw [hc] <;>
      simp only <;> omega
  | trk e j =>
    obtain ⟨he, hj⟩ := ha
    have h0 := hs.ep_lt he false
    have h1 := hs.ep_lt he true
    have b0 := hs.col_bounds he false
    have b1 := hs.col_bounds he true
    simp only [coord]
    unfold len hi lo at hj
    unfold lo
    omega
  | apex e f σ q =>
    obtain ⟨⟨-, hf, -, -⟩, -⟩ := ha
    have hx := hs.ep_lt hf σ
    have hb := hs.col_bounds hf σ
    simp only [coord]
    omega
  | park i => exact ha.elim

private theorem not_adj_park (hs : Src n E) {a : Lab} (ha : Valid n E a) (i : ℕ) :
    ¬Adj n E (.park i) a := by
  intro h
  have hx := coord_x_lt hs ha
  obtain ⟨h1, -, -, -⟩ := sq_bounds h
  rw [show (coord n E (.park i)).1 = 120 * n + 200 + 20 * i from rfl] at h1
  omega

private theorem not_adj_park_park {i j : ℕ} (hij : i ≠ j) : ¬Adj n E (.park i) (.park j) := by
  intro h
  obtain ⟨h1, h2, -, -⟩ := sq_bounds h
  simp only [coord] at h1 h2
  omega

end MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs.Internal

-- The edges of the unit disk layout: the consecutive points of the path of each source edge, and
-- the three sides of each triangle at a crossing. Every intended adjacency (`Near`) is exactly one
-- of these edges, read in one of its two directions.

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs.Internal

variable {n : ℕ} {E : List (ℕ × ℕ)}

-- The paths

-- The number of edges of the path of edge `e`.
private def Nlen (E : List (ℕ × ℕ)) (e : ℕ) : ℕ :=
  legLen E e false + legLen E e true + len E e + 1

-- Point `t` of the path of edge `e`, from the endpoint with the smaller column: its vertex, its
-- leg upwards, the track, the other leg downwards, and the other vertex.
private def seq (E : List (ℕ × ℕ)) (e t : ℕ) : Lab :=
  if t = 0 then .vtx (ep E e (sa E e))
  else if t ≤ legLen E e (sa E e) then .leg e (sa E e) (t - 1)
  else if t ≤ legLen E e (sa E e) + len E e then .trk e (t - legLen E e (sa E e) - 1)
  else if t ≤ legLen E e (sa E e) + len E e + legLen E e (!sa E e) then
    .leg e (!sa E e) (legLen E e (sa E e) + len E e + legLen E e (!sa E e) - t)
  else .vtx (ep E e (!sa E e))

private theorem legLen_sa_add (e : ℕ) :
    legLen E e (sa E e) + legLen E e (!sa E e) = legLen E e false + legLen E e true := by
  cases sa E e <;> simp [Nat.add_comm]

private theorem Nlen_eq (e : ℕ) :
    Nlen E e = legLen E e (sa E e) + len E e + legLen E e (!sa E e) + 1 := by
  have := legLen_sa_add (E := E) e
  unfold Nlen
  omega

private theorem legLen_ge (e : ℕ) (σ : Bool) : 7 ≤ legLen E e σ := by
  unfold legLen hgt
  omega

private theorem seq_zero (e : ℕ) : seq E e 0 = .vtx (ep E e (sa E e)) := by
  simp [seq]

private theorem seq_legA {e t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ legLen E e (sa E e)) :
    seq E e t = .leg e (sa E e) (t - 1) := by
  rw [seq, ite_eq_right (by omega), ite_eq_left h2]

private theorem seq_trk {e t : ℕ} (h1 : legLen E e (sa E e) < t)
    (h2 : t ≤ legLen E e (sa E e) + len E e) :
    seq E e t = .trk e (t - legLen E e (sa E e) - 1) := by
  rw [seq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]

private theorem seq_legB {e t : ℕ} (h1 : legLen E e (sa E e) + len E e < t)
    (h2 : t ≤ legLen E e (sa E e) + len E e + legLen E e (!sa E e)) :
    seq E e t = .leg e (!sa E e) (legLen E e (sa E e) + len E e + legLen E e (!sa E e) - t) := by
  rw [seq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left h2]

private theorem seq_last {e t : ℕ} (h1 : legLen E e (sa E e) + len E e + legLen E e (!sa E e) < t) :
    seq E e t = .vtx (ep E e (!sa E e)) := by
  rw [seq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

-- Positions along a path

-- The position of a point on the path of edge `e`.
private def cpos (E : List (ℕ × ℕ)) (e : ℕ) : Lab → ℕ
  | .vtx v => if v = ep E e (sa E e) then 0 else Nlen E e
  | .leg _ σ k =>
    if σ = sa E e then k + 1 else legLen E e (sa E e) + len E e + legLen E e (!sa E e) - k
  | .trk _ j => legLen E e (sa E e) + 1 + j
  | _ => 0

-- The edge of a leg, track or apex point.
private def eidx : Lab → ℕ
  | .leg e _ _ => e
  | .trk e _ => e
  | .apex e _ _ _ => e
  | _ => 0

-- Leg and track points.
private def isInt : Lab → Bool
  | .leg _ _ _ => true
  | .trk _ _ => true
  | _ => false

private def isApex : Lab → Bool
  | .apex _ _ _ _ => true
  | _ => false

private theorem not_sa_ne (e : ℕ) : (!sa E e) ≠ sa E e := by
  cases sa E e <;> decide

private theorem cpos_seq (hs : Src n E) {e t : ℕ} (he : e < E.length) (ht : t ≤ Nlen E e) :
    cpos E e (seq E e t) = t := by
  have hN := Nlen_eq (E := E) e
  have ha := legLen_ge (E := E) e (sa E e)
  by_cases h0 : t = 0
  · subst h0
    simp [seq_zero, cpos]
  by_cases h1 : t ≤ legLen E e (sa E e)
  · rw [seq_legA (by omega) h1]
    simp only [cpos, ite_true]
    omega
  by_cases h2 : t ≤ legLen E e (sa E e) + len E e
  · rw [seq_trk (by omega) h2]
    simp only [cpos]
    omega
  by_cases h3 : t ≤ legLen E e (sa E e) + len E e + legLen E e (!sa E e)
  · rw [seq_legB (by omega) h3]
    simp only [cpos, ite_eq_right (not_sa_ne e)]
    omega
  · rw [seq_last (by omega)]
    have hne : ep E e (!sa E e) ≠ ep E e (sa E e) := by
      have := hs.ep_ne he
      rcases Bool.eq_false_or_eq_true (sa E e) with h | h <;> rw [h]
      · exact this
      · exact fun h' => this h'.symm
    simp only [cpos, ite_eq_right hne]
    omega

private theorem seq_int {e t : ℕ} (h1 : 1 ≤ t) (h2 : t < Nlen E e) :
    isInt (seq E e t) = true ∧ eidx (seq E e t) = e := by
  have hN := Nlen_eq (E := E) e
  by_cases ha : t ≤ legLen E e (sa E e)
  · rw [seq_legA h1 ha]
    exact ⟨rfl, rfl⟩
  by_cases hb : t ≤ legLen E e (sa E e) + len E e
  · rw [seq_trk (by omega) hb]
    exact ⟨rfl, rfl⟩
  · rw [seq_legB (by omega) (by omega)]
    exact ⟨rfl, rfl⟩

private theorem seq_not_apex (e t : ℕ) : isApex (seq E e t) = false := by
  unfold seq
  split_ifs <;> rfl

-- The edges of the layout

-- Edge `t` of the path of edge `e`, and side `r` of the triangle at apex `q` of a crossing.
private inductive ELab
  | ch (e t : ℕ)
  | tr (e f : ℕ) (σ : Bool) (q r : ℕ)
  deriving DecidableEq

-- The two points joined by an edge of the layout.
private def ends (E : List (ℕ × ℕ)) : ELab → Lab × Lab
  | .ch e t => (seq E e t, seq E e (t + 1))
  | .tr e f σ q r =>
    if r = 0 then (.apex e f σ q, .trk e (trkAt E e (col E f σ) (q % 2)))
    else if r = 1 then (.apex e f σ q, .leg f σ (legAt E f σ (hgt e + q / 2)))
    else (.trk e (trkAt E e (col E f σ) (q % 2)), .leg f σ (legAt E f σ (hgt e + q / 2)))

private def EValid (E : List (ℕ × ℕ)) : ELab → Prop
  | .ch e t => e < E.length ∧ t < Nlen E e
  | .tr e f σ q r => Cross E e f σ ∧ q < 4 ∧ r < 3

-- The crossings: the column of endpoint `σ` of edge `f` crosses the track of edge `e`.
private def crosses (E : List (ℕ × ℕ)) : List (ℕ × ℕ × Bool) :=
  (List.range E.length).flatMap fun e => (List.range E.length).flatMap fun f =>
    ([false, true].filter fun σ => decide (Cross E e f σ)).map fun σ => (e, f, σ)

private theorem mem_crosses {c : ℕ × ℕ × Bool} : c ∈ crosses E ↔ Cross E c.1 c.2.1 c.2.2 := by
  obtain ⟨e, f, σ⟩ := c
  simp only [crosses, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨e', -, f', -, σ', ⟨-, hc⟩, h⟩
    cases h
    exact hc
  · intro hc
    exact ⟨e, hc.1.trans hc.2.1, f, hc.2.1, σ, ⟨by cases σ <;> simp, hc⟩, rfl⟩

-- The edges of the paths, and the sides of the triangles of the crossings.
private def chainEdges (E : List (ℕ × ℕ)) : List ELab :=
  (List.range E.length).flatMap fun e => (List.range (Nlen E e)).map (ELab.ch e)

private def triEdges (E : List (ℕ × ℕ)) : List ELab :=
  (crosses E).flatMap fun c =>
    (List.range 4).flatMap fun q => (List.range 3).map (ELab.tr c.1 c.2.1 c.2.2 q)

-- All edges of the layout.
private def elabs (E : List (ℕ × ℕ)) : List ELab :=
  chainEdges E ++ triEdges E

private theorem mem_elabs {el : ELab} : el ∈ elabs E ↔ EValid E el := by
  cases el with
  | ch e t =>
    simp only [elabs, chainEdges, triEdges, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_map, EValid]
    constructor
    · rintro (⟨e', he', t', ht', h⟩ | ⟨c, -, q, -, r, -, h⟩)
      · cases h
        exact ⟨he', ht'⟩
      · cases h
    · rintro ⟨he, ht⟩
      exact Or.inl ⟨e, he, t, ht, rfl⟩
  | tr e f σ q r =>
    simp only [elabs, chainEdges, triEdges, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_map, EValid]
    constructor
    · rintro (⟨e', -, t', -, h⟩ | ⟨c, hc, q', hq', r', hr', h⟩)
      · cases h
      · cases h
        exact ⟨mem_crosses.1 hc, hq', hr'⟩
    · rintro ⟨hc, hq, hr⟩
      exact Or.inr ⟨(e, f, σ), mem_crosses.2 hc, q, hq, r, hr, rfl⟩

private theorem crosses_nodup : (crosses E).Nodup := by
  unfold crosses
  refine List.nodup_flatMap.2 ⟨fun e _ => List.nodup_flatMap.2 ⟨fun f _ => ?_, ?_⟩, ?_⟩
  · refine List.Nodup.map (fun a b h => by simpa using h) (List.Nodup.filter _ ?_)
    simp
  · refine (List.pairwise_lt_range (n := E.length)).imp fun {f f'} hff' => ?_
    simp only [List.disjoint_left, List.mem_map, List.mem_filter, not_exists, not_and]
    rintro _ ⟨σ, -, rfl⟩ σ' - h
    simp only [Prod.mk.injEq] at h
    omega
  · refine (List.pairwise_lt_range (n := E.length)).imp fun {e e'} hee' => ?_
    simp only [List.disjoint_left, List.mem_flatMap, List.mem_map, List.mem_filter, not_exists,
      not_and]
    rintro _ ⟨f, -, σ, -, rfl⟩ f' - σ' - h
    simp only [Prod.mk.injEq] at h
    omega

private theorem elabs_nodup : (elabs E).Nodup := by
  unfold elabs chainEdges triEdges
  refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
  · refine List.nodup_flatMap.2 ⟨fun e _ => (List.nodup_range).map fun a b h => by cases h; rfl,
      (List.pairwise_lt_range (n := E.length)).imp fun {e e'} hee' => ?_⟩
    simp only [List.disjoint_left, List.mem_map, not_exists, not_and]
    rintro _ ⟨t, -, rfl⟩ t' - h
    cases h
    omega
  · refine List.nodup_flatMap.2 ⟨fun c _ => ?_, crosses_nodup.pairwise_of_forall_ne ?_⟩
    · refine List.nodup_flatMap.2 ⟨fun q _ => (List.nodup_range).map fun a b h => by cases h; rfl,
        (List.pairwise_lt_range (n := 4)).imp fun {q q'} hqq' => ?_⟩
      simp only [List.disjoint_left, List.mem_map, not_exists, not_and]
      rintro _ ⟨r, -, rfl⟩ r' - h
      cases h
      omega
    · rintro c - c' - hcc'
      simp only [Function.onFun, List.disjoint_left, List.mem_flatMap, List.mem_map, not_exists,
        not_and]
      rintro _ ⟨q, -, r, -, rfl⟩ q' - r' - h
      obtain ⟨e, f, σ⟩ := c
      obtain ⟨e', f', σ'⟩ := c'
      simp only [ELab.tr.injEq] at h
      obtain ⟨rfl, rfl, rfl, -, -⟩ := h
      exact hcc' rfl
  · rintro a ha b hb rfl
    simp only [List.mem_flatMap, List.mem_map] at ha hb
    obtain ⟨e, -, t, -, rfl⟩ := ha
    obtain ⟨c, -, q, -, r, -, h⟩ := hb
    cases h

-- Intended pairs are edges, and edges are intended pairs

private theorem Near.valid (hs : Src n E) {a b : Lab} (h : Near n E a b) :
    Valid n E a ∧ Valid n E b := by
  cases h with
  | vtx_leg e σ he =>
    have := legLen_ge (E := E) e σ
    exact ⟨hs.ep_lt he σ, he, by omega⟩
  | leg_leg e σ k he hk => exact ⟨⟨he, by omega⟩, he, hk⟩
  | leg_trk_lo e he =>
    have := legLen_ge (E := E) e (sa E e)
    have := hs.lo_lt_hi he
    exact ⟨⟨he, by omega⟩, he, by unfold len; omega⟩
  | leg_trk_hi e he =>
    have := legLen_ge (E := E) e (!sa E e)
    have := hs.lo_lt_hi he
    exact ⟨⟨he, by omega⟩, he, by unfold len; omega⟩
  | trk_trk e j he hj => exact ⟨⟨he, by omega⟩, he, hj⟩
  | apex_trk e f σ q hc hq =>
    have := col_le_hi (E := E) f σ
    exact ⟨⟨hc, hq⟩, hc.1.trans hc.2.1, by
      have := hc.2.2.1
      have := hc.2.2.2
      unfold trkAt len
      omega⟩
  | apex_leg e f σ q hc hq =>
    have := hc.1
    exact ⟨⟨hc, hq⟩, hc.2.1, by unfold legAt legLen hgt; omega⟩
  | trk_leg e f σ q hc hq =>
    have := hc.1
    exact ⟨⟨hc.1.trans hc.2.1, by
      have := hc.2.2.1
      have := hc.2.2.2
      unfold trkAt len
      omega⟩, hc.2.1, by unfold legAt legLen hgt; omega⟩

-- The two points of an edge are meant to be adjacent.
private theorem ends_near (hs : Src n E) {el : ELab} (hel : EValid E el) :
    Near n E (ends E el).1 (ends E el).2 ∨ Near n E (ends E el).2 (ends E el).1 := by
  cases el with
  | ch e t =>
    obtain ⟨he, ht⟩ := hel
    have hN := Nlen_eq (E := E) e
    have ha := legLen_ge (E := E) e (sa E e)
    have hb := legLen_ge (E := E) e (!sa E e)
    have hL := hs.lo_lt_hi he
    have hlen : 3 ≤ len E e := by unfold len; omega
    simp only [ends]
    by_cases h0 : t = 0
    · subst h0
      rw [seq_zero, seq_legA le_rfl (by omega)]
      exact Or.inl (Near.vtx_leg e _ he)
    by_cases h1 : t < legLen E e (sa E e)
    · rw [seq_legA (by omega) (by omega), seq_legA (by omega) (by omega)]
      have e1 : t + 1 - 1 = (t - 1) + 1 := by omega
      rw [e1]
      exact Or.inl (Near.leg_leg e _ (t - 1) he (by omega))
    by_cases h2 : t = legLen E e (sa E e)
    · subst h2
      rw [seq_legA (by omega) le_rfl, seq_trk (by omega) (by omega)]
      have e1 : legLen E e (sa E e) + 1 - legLen E e (sa E e) - 1 = 0 := by omega
      rw [e1]
      exact Or.inl (Near.leg_trk_lo e he)
    by_cases h3 : t < legLen E e (sa E e) + len E e
    · rw [seq_trk (by omega) (by omega), seq_trk (by omega) (by omega)]
      have e1 : t + 1 - legLen E e (sa E e) - 1 = (t - legLen E e (sa E e) - 1) + 1 := by omega
      rw [e1]
      exact Or.inl (Near.trk_trk e _ he (by omega))
    by_cases h4 : t = legLen E e (sa E e) + len E e
    · rw [seq_trk (by omega) (by omega), seq_legB (by omega) (by omega)]
      have e1 : t - legLen E e (sa E e) - 1 = len E e - 1 := by omega
      have e2 : legLen E e (sa E e) + len E e + legLen E e (!sa E e) - (t + 1) =
          legLen E e (!sa E e) - 1 := by omega
      rw [e1, e2]
      exact Or.inr (Near.leg_trk_hi e he)
    by_cases h5 : t < legLen E e (sa E e) + len E e + legLen E e (!sa E e)
    · rw [seq_legB (by omega) (by omega), seq_legB (by omega) (by omega)]
      have e1 : legLen E e (sa E e) + len E e + legLen E e (!sa E e) - t =
          (legLen E e (sa E e) + len E e + legLen E e (!sa E e) - (t + 1)) + 1 := by omega
      rw [e1]
      exact Or.inr (Near.leg_leg e _ _ he (by omega))
    · rw [seq_legB (by omega) (by omega), seq_last (by omega)]
      have e1 : legLen E e (sa E e) + len E e + legLen E e (!sa E e) - t = 0 := by omega
      rw [e1]
      exact Or.inr (Near.vtx_leg e _ he)
  | tr e f σ q r =>
    obtain ⟨hc, hq, hr⟩ := hel
    simp only [ends]
    by_cases r0 : r = 0
    · rw [ite_eq_left r0]
      exact Or.inl (Near.apex_trk e f σ q hc hq)
    by_cases r1 : r = 1
    · rw [ite_eq_right r0, ite_eq_left r1]
      exact Or.inl (Near.apex_leg e f σ q hc hq)
    · rw [ite_eq_right r0, ite_eq_right r1]
      exact Or.inl (Near.trk_leg e f σ q hc hq)

-- Every intended pair is an edge.
private theorem near_ends (hs : Src n E) {a b : Lab} (h : Near n E a b) :
    ∃ el, EValid E el ∧ (ends E el = (a, b) ∨ ends E el = (b, a)) := by
  cases h with
  | vtx_leg e σ he =>
    have hN := Nlen_eq (E := E) e
    have ha := legLen_ge (E := E) e (sa E e)
    have hb := legLen_ge (E := E) e (!sa E e)
    rcases sa_cases (E := E) e σ with rfl | rfl
    · refine ⟨.ch e 0, ⟨he, by omega⟩, Or.inl ?_⟩
      simp only [ends, seq_zero]
      rw [seq_legA le_rfl (by omega)]
    · refine ⟨.ch e (legLen E e (sa E e) + len E e + legLen E e (!sa E e)), ⟨he, by omega⟩,
        Or.inr ?_⟩
      simp only [ends]
      rw [seq_legB (by have := legLen_ge (E := E) e (!sa E e); omega) le_rfl, seq_last (by omega),
        Nat.sub_self]
  | leg_leg e σ k he hk =>
    have hN := Nlen_eq (E := E) e
    have ha := legLen_ge (E := E) e (sa E e)
    rcases sa_cases (E := E) e σ with rfl | rfl
    · refine ⟨.ch e (k + 1), ⟨he, by omega⟩, Or.inl ?_⟩
      simp only [ends]
      rw [seq_legA (by omega) (by omega), seq_legA (by omega) (by omega)]
      simp
    · refine ⟨.ch e (legLen E e (sa E e) + len E e + legLen E e (!sa E e) - (k + 1)),
        ⟨he, by omega⟩, Or.inr ?_⟩
      simp only [ends]
      rw [seq_legB (by omega) (by omega), seq_legB (by omega) (by omega)]
      simp only [Prod.mk.injEq, Lab.leg.injEq, true_and]
      omega
  | leg_trk_lo e he =>
    have hN := Nlen_eq (E := E) e
    have ha := legLen_ge (E := E) e (sa E e)
    have hL := hs.lo_lt_hi he
    refine ⟨.ch e (legLen E e (sa E e)), ⟨he, by omega⟩, Or.inl ?_⟩
    simp only [ends]
    rw [seq_legA (by omega) le_rfl, seq_trk (by omega) (by unfold len; omega)]
    simp
  | leg_trk_hi e he =>
    have hN := Nlen_eq (E := E) e
    have hb := legLen_ge (E := E) e (!sa E e)
    have hL := hs.lo_lt_hi he
    refine ⟨.ch e (legLen E e (sa E e) + len E e), ⟨he, by omega⟩, Or.inr ?_⟩
    simp only [ends]
    rw [seq_trk (by unfold len; omega) le_rfl, seq_legB (by omega) (by omega)]
    simp only [Prod.mk.injEq, Lab.leg.injEq, Lab.trk.injEq, true_and]
    omega
  | trk_trk e j he hj =>
    have hN := Nlen_eq (E := E) e
    refine ⟨.ch e (legLen E e (sa E e) + 1 + j), ⟨he, by omega⟩, Or.inl ?_⟩
    simp only [ends]
    rw [seq_trk (t := legLen E e (sa E e) + 1 + j) (by omega) (by omega),
      seq_trk (t := legLen E e (sa E e) + 1 + j + 1) (by omega) (by omega)]
    have e1 : legLen E e (sa E e) + 1 + j - legLen E e (sa E e) - 1 = j := by omega
    have e2 : legLen E e (sa E e) + 1 + j + 1 - legLen E e (sa E e) - 1 = j + 1 := by omega
    rw [e1, e2]
  | apex_trk e f σ q hc hq => exact ⟨.tr e f σ q 0, ⟨hc, hq, by omega⟩, Or.inl (by simp [ends])⟩
  | apex_leg e f σ q hc hq => exact ⟨.tr e f σ q 1, ⟨hc, hq, by omega⟩, Or.inl (by simp [ends])⟩
  | trk_leg e f σ q hc hq => exact ⟨.tr e f σ q 2, ⟨hc, hq, by omega⟩, Or.inl (by simp [ends])⟩

-- Reading an edge back from its two points

private def keyE (x y : Lab) : ℕ :=
  if isInt x then eidx x else eidx y

private def chKey (E : List (ℕ × ℕ)) (x y : Lab) : ELab :=
  .ch (keyE x y) (min (cpos E (keyE x y) x) (cpos E (keyE x y) y))

-- The apex of a crossing next to a track point and a leg point.
private def qOf (E : List (ℕ × ℕ)) (e f : ℕ) (σ : Bool) (j k : ℕ) : ℕ :=
  (j + 1 + lo E e - col E f σ) + 2 * (k + 1 - stubLen (pe E f σ) - hgt e)

-- The edge joining two points.
private def decE (E : List (ℕ × ℕ)) : Lab → Lab → ELab
  | .apex e f σ q, .trk _ _ => .tr e f σ q 0
  | .trk _ _, .apex e f σ q => .tr e f σ q 0
  | .apex e f σ q, .leg _ _ _ => .tr e f σ q 1
  | .leg _ _ _, .apex e f σ q => .tr e f σ q 1
  | .trk e j, .leg f σ k =>
    if e = f then chKey E (.trk e j) (.leg f σ k) else .tr e f σ (qOf E e f σ j k) 2
  | .leg f σ k, .trk e j =>
    if e = f then chKey E (.leg f σ k) (.trk e j) else .tr e f σ (qOf E e f σ j k) 2
  | x, y => chKey E x y

private theorem decE_ch {x y : Lab} (hx : isApex x = false) (hy : isApex y = false)
    (hxy : isInt x = true → isInt y = true → eidx x = eidx y) : decE E x y = chKey E x y := by
  cases x <;> cases y <;> simp_all [decE, isApex, isInt, eidx]

private theorem seq_eidx {e t : ℕ} (h : isInt (seq E e t) = true) : eidx (seq E e t) = e := by
  unfold seq at h ⊢
  split_ifs at h ⊢ <;> simp_all [isInt, eidx]

private theorem decE_ends (hs : Src n E) {el : ELab} (hel : EValid E el) :
    decE E (ends E el).1 (ends E el).2 = el ∧ decE E (ends E el).2 (ends E el).1 = el := by
  cases el with
  | ch e t =>
    obtain ⟨he, ht⟩ := hel
    simp only [ends]
    have hxy : isInt (seq E e t) = true → isInt (seq E e (t + 1)) = true →
        eidx (seq E e t) = eidx (seq E e (t + 1)) := fun h1 h2 => by
      rw [seq_eidx h1, seq_eidx h2]
    have hc1 := cpos_seq hs he ht.le
    have hc2 := cpos_seq hs he (Nat.succ_le_of_lt ht)
    -- The key edge is `e`: one of the two points lies inside the path.
    have hk1 : keyE (seq E e t) (seq E e (t + 1)) = e := by
      unfold keyE
      split_ifs with h
      · exact seq_eidx h
      · have ht0 : t = 0 := by
          by_contra h0
          exact absurd (seq_int (E := E) (e := e) (by omega) ht).1 h
        subst ht0
        exact (seq_int (by omega) (by have := legLen_ge (E := E) e false; unfold Nlen; omega)).2
    have hk2 : keyE (seq E e (t + 1)) (seq E e t) = e := by
      unfold keyE
      split_ifs with h
      · exact seq_eidx h
      · by_cases ht0 : t = 0
        · subst ht0
          exact absurd (seq_int (E := E) (e := e) (by omega)
            (by have := legLen_ge (E := E) e false; unfold Nlen; omega)).1 h
        · exact (seq_int (by omega) ht).2
    refine ⟨?_, ?_⟩
    · rw [decE_ch (seq_not_apex e t) (seq_not_apex e (t + 1)) hxy, chKey, hk1, hc1, hc2]
      simp
    · rw [decE_ch (seq_not_apex e (t + 1)) (seq_not_apex e t) (fun h1 h2 => (hxy h2 h1).symm),
        chKey, hk2, hc1, hc2]
      simp
  | tr e f σ q r =>
    obtain ⟨hc, hq, hr⟩ := hel
    have hef : e ≠ f := hc.1.ne
    simp only [ends]
    by_cases r0 : r = 0
    · subst r0
      simp [decE]
    by_cases r1 : r = 1
    · subst r1
      simp [decE]
    · obtain rfl : r = 2 := by omega
      have hq' : qOf E e f σ (trkAt E e (col E f σ) (q % 2)) (legAt E f σ (hgt e + q / 2)) = q := by
        have := hc.2.2.1
        unfold qOf trkAt legAt hgt
        omega
      simp [decE, hef, hq']

-- An edge is determined by its two points, in either order.
private theorem elab_inj (hs : Src n E) {el el' : ELab} (h : EValid E el) (h' : EValid E el')
    (heq : ends E el = ends E el' ∨ ends E el = (ends E el').swap) : el = el' := by
  rcases heq with heq | heq
  · rw [← (decE_ends hs h).1, ← (decE_ends hs h').1, heq]
  · rw [← (decE_ends hs h).1, ← (decE_ends hs h').2, heq]
    rfl

end MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs.Internal

-- The target instance of the reduction: the points of the layout, numbered; the pairs of points
-- at distance at most `1`; and the cut bound. Its pairs are exactly the edges of the layout.

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs.Internal

open MetaMathlibExt.Complexity.NPComplete.PlanarKMeans (RatCode point)

variable {n : ℕ} {E : List (ℕ × ℕ)}

-- Numbering the points

-- The positions reserved for a leg, for a track, and for the two legs and the track of an edge.
private def legSlots (E : List (ℕ × ℕ)) : ℕ :=
  3 * E.length + 10

private def trkSlots (n : ℕ) : ℕ :=
  12 * n + 12

private def edgeSlots (n : ℕ) (E : List (ℕ × ℕ)) : ℕ :=
  2 * legSlots E + trkSlots n

-- The number of points: the vertices, the positions of the edges, and eight positions for each
-- pair of edges (four apexes for each of the two columns of the second edge).
private def numPts (n : ℕ) (E : List (ℕ × ℕ)) : ℕ :=
  n + E.length * edgeSlots n E + 8 * (E.length * E.length)

-- The number of a point.
private def idx (n : ℕ) (E : List (ℕ × ℕ)) : Lab → ℕ
  | .vtx v => v
  | .leg e σ k => n + e * edgeSlots n E + cond σ (legSlots E) 0 + k
  | .trk e j => n + e * edgeSlots n E + 2 * legSlots E + j
  | .apex e f σ q => n + E.length * edgeSlots n E + 8 * (e * E.length + f) + cond σ 4 0 + q
  | .park i => i

-- The point a number is reserved for.
private def rawLab (n : ℕ) (E : List (ℕ × ℕ)) (i : ℕ) : Lab :=
  if i < n then .vtx i
  else if i < n + E.length * edgeSlots n E then
    if (i - n) % edgeSlots n E < legSlots E then
      .leg ((i - n) / edgeSlots n E) false ((i - n) % edgeSlots n E)
    else if (i - n) % edgeSlots n E < 2 * legSlots E then
      .leg ((i - n) / edgeSlots n E) true ((i - n) % edgeSlots n E - legSlots E)
    else .trk ((i - n) / edgeSlots n E) ((i - n) % edgeSlots n E - 2 * legSlots E)
  else
    .apex ((i - n - E.length * edgeSlots n E) / 8 / E.length)
      ((i - n - E.length * edgeSlots n E) / 8 % E.length)
      (decide (4 ≤ (i - n - E.length * edgeSlots n E) % 8)) ((i - n - E.length * edgeSlots n E) % 4)

-- The point with a given number: the reserved point when it belongs to the layout, and a parked
-- point otherwise.
private def lab (n : ℕ) (E : List (ℕ × ℕ)) (i : ℕ) : Lab :=
  if Valid n E (rawLab n E i) then rawLab n E i else .park i

private theorem Src.legLen_le (hs : Src n E) {e : ℕ} (he : e < E.length) (σ : Bool) :
    legLen E e σ + 3 ≤ legSlots E := by
  have := hs.pe_le he σ
  unfold legLen hgt stubLen legSlots
  split_ifs <;> omega

private theorem Src.len_lt (hs : Src n E) {e : ℕ} (he : e < E.length) : len E e < trkSlots n := by
  have h0 := hs.ep_lt he false
  have h1 := hs.ep_lt he true
  have b0 := hs.col_bounds he false
  have b1 := hs.col_bounds he true
  unfold len hi lo trkSlots
  omega

private theorem rawLab_idx (hs : Src n E) {a : Lab} (ha : Valid n E a) :
    rawLab n E (idx n E a) = a := by
  cases a with
  | vtx v =>
    have hv : v < n := ha
    simp [rawLab, idx, hv]
  | leg e σ k =>
    obtain ⟨he, hk⟩ := ha
    have hL := hs.legLen_le he σ
    have hlt : cond σ (legSlots E) 0 + k < edgeSlots n E := by
      unfold edgeSlots; cases σ <;> simp <;> omega
    have hd : (e * edgeSlots n E + (cond σ (legSlots E) 0 + k)) / edgeSlots n E = e := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, Nat.add_zero]
    have hm : (e * edgeSlots n E + (cond σ (legSlots E) 0 + k)) % edgeSlots n E =
        cond σ (legSlots E) 0 + k := by
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hlt]
    have hmS : e * edgeSlots n E + edgeSlots n E ≤ E.length * edgeSlots n E := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ he
    have hi : n + e * edgeSlots n E + cond σ (legSlots E) 0 + k - n =
        e * edgeSlots n E + (cond σ (legSlots E) 0 + k) := by omega
    simp only [rawLab, idx, hi, hd, hm]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    cases σ
    · simp only [Bool.cond_false, Nat.zero_add]
      rw [ite_eq_left (by omega)]
    · simp only [Bool.cond_true]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1
      omega
  | trk e j =>
    obtain ⟨he, hj⟩ := ha
    have hl := hs.len_lt he
    have hlt : 2 * legSlots E + j < edgeSlots n E := by unfold edgeSlots; omega
    have hd : (e * edgeSlots n E + (2 * legSlots E + j)) / edgeSlots n E = e := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, Nat.add_zero]
    have hm : (e * edgeSlots n E + (2 * legSlots E + j)) % edgeSlots n E = 2 * legSlots E + j := by
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hlt]
    have hmS : e * edgeSlots n E + edgeSlots n E ≤ E.length * edgeSlots n E := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ he
    have hi : n + e * edgeSlots n E + 2 * legSlots E + j - n =
        e * edgeSlots n E + (2 * legSlots E + j) := by omega
    simp only [rawLab, idx, hi, hd, hm]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    congr 1
    omega
  | apex e f σ q =>
    obtain ⟨⟨hef, hf, -, -⟩, hq⟩ := ha
    have hd : (e * E.length + f) / E.length = e := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hf, Nat.add_zero]
    have hm : (e * E.length + f) % E.length = f := by
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hf]
    have hi : n + E.length * edgeSlots n E + 8 * (e * E.length + f) + cond σ 4 0 + q - n -
        E.length * edgeSlots n E = 8 * (e * E.length + f) + (cond σ 4 0 + q) := by omega
    have h8 : (8 * (e * E.length + f) + (cond σ 4 0 + q)) / 8 = e * E.length + f := by
      cases σ <;> simp <;> omega
    simp only [rawLab, idx, hi, h8, hd, hm]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    cases σ <;> simp <;> omega
  | park i => exact ha.elim

private theorem idx_rawLab {i : ℕ} (h : Valid n E (rawLab n E i)) : idx n E (rawLab n E i) = i := by
  have h1 := Nat.div_add_mod' (i - n) (edgeSlots n E)
  unfold rawLab at h ⊢
  split_ifs at h ⊢ with h2 h3 h4 h5
  · rfl
  · simp only [idx, Bool.cond_false]
    omega
  · simp only [idx, Bool.cond_true]
    omega
  · simp only [idx]
    omega
  · obtain ⟨⟨-, hf, -, -⟩, -⟩ := h
    have hm : 0 < E.length := by omega
    have h6 := Nat.div_add_mod' ((i - n - E.length * edgeSlots n E) / 8) E.length
    have h7 : cond (decide (4 ≤ (i - n - E.length * edgeSlots n E) % 8)) 4 0 +
        (i - n - E.length * edgeSlots n E) % 4 = (i - n - E.length * edgeSlots n E) % 8 := by
      by_cases h : 4 ≤ (i - n - E.length * edgeSlots n E) % 8 <;> simp [h] <;> omega
    simp only [idx]
    omega

private theorem lab_idx (hs : Src n E) {a : Lab} (ha : Valid n E a) : lab n E (idx n E a) = a := by
  unfold lab
  rw [rawLab_idx hs ha, ite_eq_left ha]

private theorem lab_spec (i : ℕ) :
    (Valid n E (lab n E i) ∧ idx n E (lab n E i) = i) ∨ lab n E i = .park i := by
  unfold lab
  split_ifs with h
  · exact Or.inl ⟨h, idx_rawLab h⟩
  · exact Or.inr rfl

private theorem idx_lt (hs : Src n E) {a : Lab} (ha : Valid n E a) : idx n E a < numPts n E := by
  cases a with
  | vtx v =>
    have hv : v < n := ha
    simp only [idx, numPts]
    omega
  | leg e σ k =>
    obtain ⟨he, hk⟩ := ha
    have hL := hs.legLen_le he σ
    have hmS : e * edgeSlots n E + edgeSlots n E ≤ E.length * edgeSlots n E := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ he
    simp only [idx, numPts]
    unfold edgeSlots at hmS ⊢
    cases σ <;> simp <;> omega
  | trk e j =>
    obtain ⟨he, hj⟩ := ha
    have hl := hs.len_lt he
    have hmS : e * edgeSlots n E + edgeSlots n E ≤ E.length * edgeSlots n E := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ he
    simp only [idx, numPts]
    unfold edgeSlots at hmS ⊢
    omega
  | apex e f σ q =>
    obtain ⟨⟨hef, hf, -, -⟩, hq⟩ := ha
    have hmS : e * E.length + E.length ≤ E.length * E.length := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    simp only [idx, numPts]
    cases σ <;> simp <;> omega
  | park i => exact ha.elim

private theorem idx_inj (hs : Src n E) {a b : Lab} (ha : Valid n E a) (hb : Valid n E b)
    (h : idx n E a = idx n E b) : a = b := by
  rw [← lab_idx hs ha, ← lab_idx hs hb, h]

private theorem idx_lab {i : ℕ} (h : Valid n E (lab n E i)) : idx n E (lab n E i) = i := by
  rcases lab_spec (n := n) (E := E) i with ⟨-, h'⟩ | h'
  · exact h'
  · rw [h'] at h
    exact h.elim

-- The target instance

-- A point given in tenths, as a pair of rational codes.
private def toPt (c : ℕ × ℕ) : RatCode × RatCode :=
  (((c.1, 0), 10), ((c.2, 0), 10))

private instance instDecidableAdj (a b : Lab) : Decidable (Adj n E a b) :=
  Int.decLe _ _

private def tgtP (n : ℕ) (E : List (ℕ × ℕ)) : List (RatCode × RatCode) :=
  (List.range (numPts n E)).map fun i => toPt (coord n E (lab n E i))

private def tgtE (n : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range (numPts n E)).flatMap fun a =>
    ((List.range (numPts n E)).filter fun b =>
      decide (a < b ∧ Adj n E (lab n E a) (lab n E b))).map fun b => (a, b)

private def tgtK (E : List (ℕ × ℕ)) (K : ℕ) : ℕ :=
  K + ((List.range E.length).map fun e => Nlen E e - 1).sum + 8 * (crosses E).length

private theorem mem_tgtE {p : ℕ × ℕ} :
    p ∈ tgtE n E ↔ p.1 < p.2 ∧ p.2 < numPts n E ∧ Adj n E (lab n E p.1) (lab n E p.2) := by
  obtain ⟨a, b⟩ := p
  simp only [tgtE, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a', -, b', ⟨hb', hab, hadj⟩, rfl, rfl⟩
    exact ⟨hab, hb', hadj⟩
  · rintro ⟨hab, hb, hadj⟩
    exact ⟨a, by omega, b, ⟨hb, hab, hadj⟩, rfl, rfl⟩

private theorem tgtE_nodup : (tgtE n E).Nodup := by
  unfold tgtE
  refine List.nodup_flatMap.2 ⟨fun a _ => (List.nodup_range.filter _).map fun b b' h => by
    simpa using h, (List.pairwise_lt_range (n := numPts n E)).imp fun {a a'} haa' => ?_⟩
  simp only [List.disjoint_left, List.mem_map, List.mem_filter, not_exists, not_and]
  rintro _ ⟨b, -, rfl⟩ b' - h
  simp only [Prod.mk.injEq] at h
  omega

-- A pair of numbers at distance at most `1` numbers two points of the layout.
private theorem valid_of_adj (hs : Src n E) {a b : ℕ} (hab : a ≠ b)
    (h : Adj n E (lab n E a) (lab n E b)) : Valid n E (lab n E a) ∧ Valid n E (lab n E b) := by
  rcases lab_spec (n := n) (E := E) a with ⟨ha, -⟩ | ha <;>
    rcases lab_spec (n := n) (E := E) b with ⟨hb, -⟩ | hb
  · exact ⟨ha, hb⟩
  · rw [hb] at h
    exact absurd (adj_symm h) (not_adj_park hs ha b)
  · rw [ha] at h
    exact absurd h (not_adj_park hs hb a)
  · rw [ha, hb] at h
    exact absurd h (not_adj_park_park hab)

-- The numbers of the two points of an edge, the smaller one first.
private def pairOf (n : ℕ) (E : List (ℕ × ℕ)) (el : ELab) : ℕ × ℕ :=
  (min (idx n E (ends E el).1) (idx n E (ends E el).2),
    max (idx n E (ends E el).1) (idx n E (ends E el).2))

private theorem pairOf_nodup (hs : Src n E) : ((elabs E).map (pairOf n E)).Nodup := by
  refine elabs_nodup.map_on fun el hel el' hel' h => ?_
  have hv := mem_elabs.1 hel
  have hv' := mem_elabs.1 hel'
  have hn := ends_near hs hv
  have hn' := ends_near hs hv'
  have va : Valid n E (ends E el).1 ∧ Valid n E (ends E el).2 := by
    rcases hn with h1 | h1
    · exact h1.valid hs
    · exact (h1.valid hs).symm
  have va' : Valid n E (ends E el').1 ∧ Valid n E (ends E el').2 := by
    rcases hn' with h1 | h1
    · exact h1.valid hs
    · exact (h1.valid hs).symm
  simp only [pairOf, Prod.mk.injEq] at h
  refine elab_inj hs hv hv' ?_
  have key : (idx n E (ends E el).1 = idx n E (ends E el').1 ∧
      idx n E (ends E el).2 = idx n E (ends E el').2) ∨
      (idx n E (ends E el).1 = idx n E (ends E el').2 ∧
      idx n E (ends E el).2 = idx n E (ends E el').1) := by omega
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Prod.ext (idx_inj hs va.1 va'.1 h1) (idx_inj hs va.2 va'.2 h2))
  · exact Or.inr (Prod.ext (idx_inj hs va.1 va'.2 h1) (idx_inj hs va.2 va'.1 h2))

-- The pairs of the target are exactly the edges of the layout.
private theorem tgtE_perm (hs : Src n E) : (tgtE n E).Perm ((elabs E).map (pairOf n E)) := by
  rw [List.perm_ext_iff_of_nodup tgtE_nodup (pairOf_nodup hs)]
  rintro ⟨a, b⟩
  rw [mem_tgtE, List.mem_map]
  dsimp only
  constructor
  · rintro ⟨hab, hb, h⟩
    obtain ⟨ha', hb'⟩ := valid_of_adj hs (by omega) h
    have hia := idx_lab ha'
    have hib := idx_lab hb'
    have hne : lab n E a ≠ lab n E b := fun h' => by
      have := congrArg (idx n E) h'
      omega
    obtain ⟨el, hel, hends⟩ : ∃ el, EValid E el ∧
        (ends E el = (lab n E a, lab n E b) ∨ ends E el = (lab n E b, lab n E a)) := by
      rcases near_of_adj hs ha' hb' hne h with h' | h'
      · exact near_ends hs h'
      · obtain ⟨el, hel, h''⟩ := near_ends hs h'
        exact ⟨el, hel, h''.symm⟩
    refine ⟨el, mem_elabs.2 hel, ?_⟩
    rcases hends with h' | h' <;> simp only [pairOf, h', hia, hib, Prod.mk.injEq] <;> omega
  · rintro ⟨el, hel, hp⟩
    have hv := mem_elabs.1 hel
    have hn := ends_near hs hv
    have va : Valid n E (ends E el).1 ∧ Valid n E (ends E el).2 := by
      rcases hn with h1 | h1
      · exact h1.valid hs
      · exact (h1.valid hs).symm
    have hadj : Adj n E (ends E el).1 (ends E el).2 := by
      rcases hn with h1 | h1
      · exact adj_of_near hs h1
      · exact adj_symm (adj_of_near hs h1)
    have hne : (ends E el).1 ≠ (ends E el).2 := by
      intro h'
      rcases hn with h1 | h1
      · exact coord_ne_of_near hs h1 (by rw [h'])
      · exact coord_ne_of_near hs h1 (by rw [h'])
    have hine : idx n E (ends E el).1 ≠ idx n E (ends E el).2 := fun h' =>
      hne (idx_inj hs va.1 va.2 h')
    have h1 := idx_lt hs va.1
    have h2 := idx_lt hs va.2
    have l1 := lab_idx hs va.1
    have l2 := lab_idx hs va.2
    simp only [pairOf, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    rcases le_total (idx n E (ends E el).1) (idx n E (ends E el).2) with h' | h'
    · rw [min_eq_left h', max_eq_right h', l1, l2]
      exact ⟨by omega, h2, hadj⟩
    · rw [min_eq_right h', max_eq_left h', l1, l2]
      exact ⟨by omega, h1, adj_symm hadj⟩

-- Counting cut edges

-- The pair `p` has exactly one endpoint in `S`.
private def cutB (S : Finset ℕ) (p : ℕ × ℕ) : Bool :=
  decide ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S))

-- The side of a point.
private def sd (n : ℕ) (E : List (ℕ × ℕ)) (S : Finset ℕ) (a : Lab) : Bool :=
  decide (idx n E a ∈ S)

private theorem cutB_eq (S : Finset ℕ) (a b : ℕ) :
    cutB S (a, b) = (decide (a ∈ S) != decide (b ∈ S)) := by
  unfold cutB
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]

private theorem cutB_pairOf (S : Finset ℕ) (el : ELab) :
    cutB S (pairOf n E el) = (sd n E S (ends E el).1 != sd n E S (ends E el).2) := by
  unfold pairOf sd
  rcases le_total (idx n E (ends E el).1) (idx n E (ends E el).2) with h | h
  · rw [min_eq_left h, max_eq_right h, cutB_eq]
  · rw [min_eq_right h, max_eq_left h, cutB_eq]
    cases decide (idx n E (ends E el).1 ∈ S) <;> cases decide (idx n E (ends E el).2 ∈ S) <;> rfl

private theorem countP_tgtE (hs : Src n E) (S : Finset ℕ) :
    (tgtE n E).countP (cutB S) =
      (elabs E).countP fun el => sd n E S (ends E el).1 != sd n E S (ends E el).2 := by
  rw [(tgtE_perm hs).countP_eq, List.countP_map]
  congr 1
  funext el
  exact cutB_pairOf S el

private theorem countP_elabs (g : ELab → Bool) :
    (elabs E).countP g =
      ((List.range E.length).map fun e => (List.range (Nlen E e)).countP fun t => g (.ch e t)).sum +
      ((crosses E).map fun c => ((List.range 4).map fun q =>
        (List.range 3).countP fun r => g (.tr c.1 c.2.1 c.2.2 q r)).sum).sum := by
  simp only [elabs, chainEdges, triEdges, List.countP_append, List.countP_flatMap,
    Function.comp_def, List.countP_map]

end MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs.Internal

-- Cuts of the layout. A path with an odd number of edges has at most all its edges but one in a
-- cut, plus one more exactly when its two ends are separated; a triangle has at most two of its
-- three sides in a cut. Both bounds are reached together, so the layout has a cut of size
-- `K + Σ (Nlen e - 1) + 8 X` (with `X` crossings) exactly when the source graph has a cut of
-- size `K`.

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs.Internal

open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutFeasible)

variable {n : ℕ} {E : List (ℕ × ℕ)}

-- Paths and triangles

-- Along a path, the number of switches between the two sides has the parity of the switch
-- between its ends, and is at most the number of edges.
private theorem countP_switch (s : ℕ → Bool) (N : ℕ) :
    (List.range N).countP (fun t => s t != s (t + 1)) % 2 = (if s 0 = s N then 0 else 1) ∧
      (List.range N).countP (fun t => s t != s (t + 1)) ≤ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.countP_append]
    simp only [List.countP_cons, List.countP_nil, Nat.zero_add]
    generalize (List.range N).countP (fun t => s t != s (t + 1)) = c at ih ⊢
    obtain ⟨ih1, ih2⟩ := ih
    generalize s 0 = a at ih1 ⊢
    generalize s N = b at ih1 ⊢
    generalize s (N + 1) = d
    cases a <;> cases b <;> cases d <;>
      simp only [bne_self_eq_false, Bool.true_bne, Bool.false_bne, Bool.not_false,
        Bool.false_eq_true, ite_false, ite_true, reduceCtorEq] at ih1 ⊢ <;> omega

private theorem seq_valid (hs : Src n E) {e t : ℕ} (he : e < E.length) (ht : t ≤ Nlen E e) :
    Valid n E (seq E e t) := by
  have hN := Nlen_eq (E := E) e
  by_cases h0 : t = 0
  · subst h0
    rw [seq_zero]
    exact hs.ep_lt he _
  by_cases h1 : t ≤ legLen E e (sa E e)
  · rw [seq_legA (by omega) h1]
    exact ⟨he, by omega⟩
  by_cases h2 : t ≤ legLen E e (sa E e) + len E e
  · rw [seq_trk (by omega) h2]
    exact ⟨he, by omega⟩
  by_cases h3 : t ≤ legLen E e (sa E e) + len E e + legLen E e (!sa E e)
  · rw [seq_legB (by omega) h3]
    exact ⟨he, by omega⟩
  · rw [seq_last (by omega)]
    exact hs.ep_lt he _

private theorem Nlen_odd (hs : Src n E) {e : ℕ} (he : e < E.length) : Nlen E e % 2 = 1 := by
  have := hs.even_points he
  unfold Nlen
  omega

-- The ends of the path of edge `e` are separated by `S` exactly when edge `e` is cut.
private theorem sep_eq_cut (S : Finset ℕ) (e : ℕ) :
    (if decide (ep E e (sa E e) ∈ S) = decide (ep E e (!sa E e) ∈ S) then 0 else 1) =
      (if cutB S (E.getD e (0, 0)) then 1 else 0) := by
  unfold ep
  generalize E.getD e (0, 0) = p
  by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S <;> cases sa E e <;> simp [cutB, h1, h2]

-- The number of cut pairs of a list, position by position.
private theorem countP_eq_sum {α : Type*} (p : α → Bool) (l : List α) (d : α) :
    l.countP p = ((List.range l.length).map fun i => if p (l.getD i d) then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
      List.countP_cons, ih]
    simp only [Function.comp_def, List.getD_cons_zero, List.getD_cons_succ]
    omega

private theorem source_cut (S : Finset ℕ) :
    ((List.range E.length).map fun e =>
      if decide (ep E e (sa E e) ∈ S) = decide (ep E e (!sa E e) ∈ S) then 0 else 1).sum =
      E.countP (cutB S) := by
  rw [countP_eq_sum _ _ (0, 0)]
  congr 1
  exact List.map_congr_left fun e _ => sep_eq_cut S e

-- Upper bound for a path.
private theorem chain_le (hs : Src n E) (S : Finset ℕ) {e : ℕ} (he : e < E.length) :
    (List.range (Nlen E e)).countP (fun t =>
      sd n E S (seq E e t) != sd n E S (seq E e (t + 1))) ≤
      Nlen E e - 1 +
        (if decide (ep E e (sa E e) ∈ S) = decide (ep E e (!sa E e) ∈ S) then 0 else 1) := by
  obtain ⟨h1, h2⟩ := countP_switch (fun t => sd n E S (seq E e t)) (Nlen E e)
  have hodd := Nlen_odd hs he
  have hN := Nlen_eq (E := E) e
  have h0 : sd n E S (seq E e 0) = decide (ep E e (sa E e) ∈ S) := by rw [seq_zero]; rfl
  have hl : sd n E S (seq E e (Nlen E e)) = decide (ep E e (!sa E e) ∈ S) := by
    rw [seq_last (by omega)]
    rfl
  simp only [h0, hl] at h1
  split_ifs at h1 ⊢ <;> omega

-- Upper bound for a triangle.
private theorem tri_le (S : Finset ℕ) (e f : ℕ) (σ : Bool) (q : ℕ) :
    (List.range 3).countP (fun r =>
      sd n E S (ends E (.tr e f σ q r)).1 != sd n E S (ends E (.tr e f σ q r)).2) ≤ 2 := by
  rw [show List.range 3 = [0, 1, 2] from rfl]
  simp only [List.countP_cons, List.countP_nil, ends]
  simp only [ite_true, one_ne_zero, ite_false, show (2 : ℕ) ≠ 0 by omega,
    show (2 : ℕ) ≠ 1 by omega]
  generalize sd n E S (.apex e f σ q) = a
  generalize sd n E S (.trk e (trkAt E e (col E f σ) (q % 2))) = b
  generalize sd n E S (.leg f σ (legAt E f σ (hgt e + q / 2))) = c
  cases a <;> cases b <;> cases c <;> decide

-- Extending a cut of the source graph

-- The side of every point of the layout, for a set `S` of source vertices: along each path the
-- sides alternate from its first vertex; an apex lies opposite the leg point of its triangle.
private def sideL (E : List (ℕ × ℕ)) (S : Finset ℕ) : Lab → Bool
  | .vtx v => decide (v ∈ S)
  | .leg e σ k => xor (decide (ep E e (sa E e) ∈ S)) (cpos E e (.leg e σ k) % 2 == 1)
  | .trk e j => xor (decide (ep E e (sa E e) ∈ S)) (cpos E e (.trk e j) % 2 == 1)
  | .apex e f σ q =>
    !(xor (decide (ep E f (sa E f) ∈ S))
      (cpos E f (.leg f σ (legAt E f σ (hgt e + q / 2))) % 2 == 1))
  | .park _ => false

private def extS (n : ℕ) (E : List (ℕ × ℕ)) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range (numPts n E)).filter fun i => sideL E S (lab n E i)

private theorem sd_extS (hs : Src n E) (S : Finset ℕ) {a : Lab} (ha : Valid n E a) :
    sd n E (extS n E S) a = sideL E S a := by
  unfold sd extS
  simp [Finset.mem_filter, idx_lt hs ha, lab_idx hs ha]

private theorem sideL_seq (hs : Src n E) (S : Finset ℕ) {e t : ℕ} (he : e < E.length)
    (ht : t < Nlen E e) :
    sideL E S (seq E e t) = xor (decide (ep E e (sa E e) ∈ S)) (t % 2 == 1) := by
  by_cases h0 : t = 0
  · subst h0
    rw [seq_zero]
    simp [sideL]
  · obtain ⟨hi, hx⟩ := seq_int (E := E) (e := e) (by omega) ht
    have hc := cpos_seq hs he ht.le
    generalize hl : seq E e t = l at hi hx hc
    cases l with
    | leg e' σ k =>
      simp only [eidx] at hx
      subst hx
      simp only [sideL, hc]
    | trk e' j =>
      simp only [eidx] at hx
      subst hx
      simp only [sideL, hc]
    | _ => simp [isInt] at hi

-- Exact count for a path under the extended cut.
private theorem chain_eq (hs : Src n E) (S : Finset ℕ) {e : ℕ} (he : e < E.length) :
    (List.range (Nlen E e)).countP (fun t =>
      sd n E (extS n E S) (seq E e t) != sd n E (extS n E S) (seq E e (t + 1))) =
      Nlen E e - 1 +
        (if decide (ep E e (sa E e) ∈ S) = decide (ep E e (!sa E e) ∈ S) then 0 else 1) := by
  have hodd := Nlen_odd hs he
  have hN := Nlen_eq (E := E) e
  have hpos : 1 ≤ Nlen E e := by omega
  have hsd : ∀ t, t ≤ Nlen E e → sd n E (extS n E S) (seq E e t) = sideL E S (seq E e t) :=
    fun t ht => sd_extS hs S (seq_valid hs he ht)
  obtain ⟨k, hk⟩ : ∃ k, Nlen E e = k + 1 := ⟨Nlen E e - 1, by omega⟩
  rw [hk, List.range_succ, List.countP_append]
  have hall : (List.range k).countP (fun t =>
      sd n E (extS n E S) (seq E e t) != sd n E (extS n E S) (seq E e (t + 1))) = k := by
    rw [List.countP_eq_length.2]
    · exact List.length_range
    · intro t ht
      rw [List.mem_range] at ht
      rw [hsd t (by omega), hsd (t + 1) (by omega), sideL_seq hs S he (by omega),
        sideL_seq hs S he (by omega)]
      cases decide (ep E e (sa E e) ∈ S) <;> rcases Nat.mod_two_eq_zero_or_one t with h | h <;>
        simp [h, Nat.add_mod]
  rw [hall]
  simp only [List.countP_cons, List.countP_nil, Nat.zero_add, Nat.add_sub_cancel]
  rw [hsd k (by omega), hsd (k + 1) (by omega), sideL_seq hs S he (by omega), ← hk,
    seq_last (by omega)]
  have hk2 : k % 2 = 0 := by omega
  simp only [sideL, hk2]
  cases decide (ep E e (sa E e) ∈ S) <;> cases decide (ep E e (!sa E e) ∈ S) <;> simp

-- Exact count for a triangle under the extended cut.
private theorem tri_eq (hs : Src n E) (S : Finset ℕ) {e f : ℕ} {σ : Bool} {q : ℕ}
    (hc : Cross E e f σ) (hq : q < 4) :
    (List.range 3).countP (fun r =>
      sd n E (extS n E S) (ends E (.tr e f σ q r)).1 !=
        sd n E (extS n E S) (ends E (.tr e f σ q r)).2) = 2 := by
  have hA : Valid n E (.apex e f σ q) := ⟨hc, hq⟩
  obtain ⟨hT, hG⟩ := (Near.trk_leg (n := n) e f σ q hc hq).valid hs
  rw [show List.range 3 = [0, 1, 2] from rfl]
  simp only [List.countP_cons, List.countP_nil, ends]
  simp only [ite_true, one_ne_zero, ite_false, show (2 : ℕ) ≠ 0 by omega,
    show (2 : ℕ) ≠ 1 by omega]
  rw [sd_extS hs S hA, sd_extS hs S hT, sd_extS hs S hG,
    show sideL E S (.apex e f σ q) = !(sideL E S (.leg f σ (legAt E f σ (hgt e + q / 2)))) from
      rfl]
  generalize sideL E S (.leg f σ (legAt E f σ (hgt e + q / 2))) = c
  generalize sideL E S (.trk e (trkAt E e (col E f σ) (q % 2))) = b
  cases b <;> cases c <;> decide

-- The cut equivalence

private theorem feasible_iff_countP {N K : ℕ} {L : List (ℕ × ℕ)} :
    MaxCutFeasible (N, L, K) ↔ ∃ S : Finset ℕ, (∀ v ∈ S, v < N) ∧ K ≤ L.countP (cutB S) := by
  constructor
  · rintro ⟨S, hS, cut, hsub, hK, hcut⟩
    refine ⟨S, hS, hK.trans ?_⟩
    have h1 : cut.countP (cutB S) = cut.length :=
      List.countP_eq_length.2 fun p hp => by simpa [cutB] using hcut p hp
    rw [← h1]
    exact hsub.countP_le
  · rintro ⟨S, hS, hK⟩
    refine ⟨S, hS, L.filter (cutB S), List.filter_sublist, ?_, fun p hp => ?_⟩
    · rw [← List.countP_eq_length_filter]
      exact hK
    · have := (List.mem_filter.1 hp).2
      simpa [cutB] using this

private theorem sum_tri (g : ELab → Bool) (hg : ∀ c ∈ crosses E, ∀ q < 4,
    (List.range 3).countP (fun r => g (.tr c.1 c.2.1 c.2.2 q r)) ≤ 2) :
    ((crosses E).map fun c => ((List.range 4).map fun q =>
      (List.range 3).countP fun r => g (.tr c.1 c.2.1 c.2.2 q r)).sum).sum ≤
      8 * (crosses E).length := by
  calc ((crosses E).map fun c => ((List.range 4).map fun q =>
          (List.range 3).countP fun r => g (.tr c.1 c.2.1 c.2.2 q r)).sum).sum
      ≤ ((crosses E).map fun _ => 8).sum := by
        refine List.sum_le_sum fun c hc => ?_
        calc ((List.range 4).map fun q =>
              (List.range 3).countP fun r => g (.tr c.1 c.2.1 c.2.2 q r)).sum
            ≤ ((List.range 4).map fun _ => 2).sum :=
              List.sum_le_sum fun q hq => hg c hc q (List.mem_range.1 hq)
          _ = 8 := rfl
    _ = 8 * (crosses E).length := by simp [List.map_const', List.sum_replicate, Nat.mul_comm]

private theorem sum_tri_eq (g : ELab → Bool) (hg : ∀ c ∈ crosses E, ∀ q < 4,
    (List.range 3).countP (fun r => g (.tr c.1 c.2.1 c.2.2 q r)) = 2) :
    ((crosses E).map fun c => ((List.range 4).map fun q =>
      (List.range 3).countP fun r => g (.tr c.1 c.2.1 c.2.2 q r)).sum).sum =
      8 * (crosses E).length := by
  calc ((crosses E).map fun c => ((List.range 4).map fun q =>
          (List.range 3).countP fun r => g (.tr c.1 c.2.1 c.2.2 q r)).sum).sum
      = ((crosses E).map fun _ => 8).sum := by
        congr 1
        refine List.map_congr_left fun c hc => ?_
        calc ((List.range 4).map fun q =>
              (List.range 3).countP fun r => g (.tr c.1 c.2.1 c.2.2 q r)).sum
            = ((List.range 4).map fun _ => 2).sum := by
              congr 1
              exact List.map_congr_left fun q hq => hg c hc q (List.mem_range.1 hq)
          _ = 8 := rfl
    _ = 8 * (crosses E).length := by simp [List.map_const', List.sum_replicate, Nat.mul_comm]

-- MAX CUT on the source graph and on the layout are equivalent.
private theorem maxCut_iff (hs : Src n E) (K : ℕ) :
    MaxCutFeasible (n, E, K) ↔ MaxCutFeasible (numPts n E, tgtE n E, tgtK E K) := by
  rw [feasible_iff_countP, feasible_iff_countP]
  constructor
  · rintro ⟨S, -, hK⟩
    refine ⟨extS n E S, fun v hv => ?_, ?_⟩
    · simp only [extS, Finset.mem_filter, Finset.mem_range] at hv
      exact hv.1
    rw [countP_tgtE hs, countP_elabs]
    have hch : ((List.range E.length).map fun e => (List.range (Nlen E e)).countP fun t =>
        sd n E (extS n E S) (ends E (.ch e t)).1 != sd n E (extS n E S) (ends E (.ch e t)).2).sum =
        ((List.range E.length).map fun e => Nlen E e - 1).sum + E.countP (cutB S) := by
      rw [← source_cut S, ← List.sum_map_add]
      congr 1
      exact List.map_congr_left fun e he => chain_eq hs S (List.mem_range.1 he)
    have htri := sum_tri_eq (E := E)
      (fun el => sd n E (extS n E S) (ends E el).1 != sd n E (extS n E S) (ends E el).2)
      fun c hc q hq => tri_eq hs S (mem_crosses.1 hc) hq
    beta_reduce at htri
    rw [hch, htri]
    unfold tgtK
    omega
  · rintro ⟨S', hS', hK'⟩
    refine ⟨S'.filter (· < n), fun v hv => (Finset.mem_filter.1 hv).2, ?_⟩
    rw [countP_tgtE hs, countP_elabs] at hK'
    have hsrc : E.countP (cutB S') = E.countP (cutB (S'.filter (· < n))) := by
      refine List.countP_congr fun p hp => ?_
      obtain ⟨h1, h2, -⟩ := hs.bound p hp
      simp [cutB, Finset.mem_filter, h1, h2]
    have hch : ((List.range E.length).map fun e => (List.range (Nlen E e)).countP fun t =>
        sd n E S' (ends E (.ch e t)).1 != sd n E S' (ends E (.ch e t)).2).sum ≤
        ((List.range E.length).map fun e => Nlen E e - 1).sum + E.countP (cutB S') := by
      rw [← source_cut S', ← List.sum_map_add]
      exact List.sum_le_sum fun e he => chain_le hs S' (List.mem_range.1 he)
    have htri := sum_tri (E := E) (fun el => sd n E S' (ends E el).1 != sd n E S' (ends E el).2)
      fun c _ q _ => tri_le S' c.1 c.2.1 c.2.2 q
    beta_reduce at htri
    unfold tgtK at hK'
    omega

end MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs.Internal

-- The target instance is well formed: its points are distinct and its edge list is the unit
-- disk graph of its points.

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs.Internal

open MetaMathlibExt.Complexity.NPComplete.PlanarKMeans (RatCode point)
open MetaMathlibExt.Complexity.NPComplete.UnitDiskDominatingSet (unitDiskGraph)
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutFeasible)

variable {n : ℕ} {E : List (ℕ × ℕ)}

private def target (n : ℕ) (E : List (ℕ × ℕ)) (K : ℕ) : MaxCutUnitDiskGraphsInstance :=
  (tgtP n E, tgtE n E, tgtK E K)

-- Two points given in tenths are at distance at most `1` exactly when their squared distance is
-- at most `100` hundredths.
private theorem dist_toPt (c d : ℕ × ℕ) :
    dist (point (toPt c)) (point (toPt d)) ≤ 1 ↔
      ((c.1 : ℤ) - d.1) ^ 2 + ((c.2 : ℤ) - d.2) ^ 2 ≤ 100 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_left zero_le_one, one_pow]
  simp only [Fin.sum_univ_two, point, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.dist_eq, sq_abs, toPt, RatCode.val]
  push_cast
  constructor <;> intro h
  · have h' : ((c.1 : ℝ) - d.1) ^ 2 + ((c.2 : ℝ) - d.2) ^ 2 ≤ 100 := by nlinarith [h]
    exact_mod_cast h'
  · have h' : ((c.1 : ℝ) - d.1) ^ 2 + ((c.2 : ℝ) - d.2) ^ 2 ≤ 100 := by exact_mod_cast h
    nlinarith [h']

private theorem length_tgtP : (tgtP n E).length = numPts n E := by
  simp [tgtP]

private theorem getElem_tgtP {i : ℕ} (hi : i < (tgtP n E).length) :
    (tgtP n E)[i] = toPt (coord n E (lab n E i)) := by
  simp [tgtP]

-- Distinct numbers are distinct points.
private theorem coord_lab_inj (hs : Src n E) {i j : ℕ}
    (h : coord n E (lab n E i) = coord n E (lab n E j)) : i = j := by
  by_contra hij
  have hadj : Adj n E (lab n E i) (lab n E j) := by
    unfold Adj
    rw [h, sub_self, sub_self]
    norm_num
  obtain ⟨hi, hj⟩ := valid_of_adj hs hij hadj
  have hne : lab n E i ≠ lab n E j := fun h' => hij (by rw [← idx_lab hi, ← idx_lab hj, h'])
  rcases near_of_adj hs hi hj hne hadj with h' | h'
  · exact coord_ne_of_near hs h' h
  · exact coord_ne_of_near hs h' h.symm

private theorem wellFormed_target (hs : Src n E) {K : ℕ} (hK : 0 < K) :
    WellFormed (target n E K) := by
  refine ⟨?_, ?_, ⟨tgtE_nodup, ?_⟩, ?_, ?_⟩
  · intro p hp
    simp only [target, tgtP, List.mem_map] at hp
    obtain ⟨i, -, rfl⟩ := hp
    simp [toPt]
  · simp only [target, tgtP, List.map_map]
    refine List.Nodup.map_on (fun i _ j _ h => coord_lab_inj hs ?_) List.nodup_range
    simp only [Function.comp_apply, toPt, RatCode.val, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : (coord n E (lab n E i)).1 = (coord n E (lab n E j)).1 := by
      have : ((coord n E (lab n E i)).1 : ℚ) = (coord n E (lab n E j)).1 := by
        push_cast at h1
        linarith
      exact_mod_cast this
    have e2 : (coord n E (lab n E i)).2 = (coord n E (lab n E j)).2 := by
      have : ((coord n E (lab n E i)).2 : ℚ) = (coord n E (lab n E j)).2 := by
        push_cast at h2
        linarith
      exact_mod_cast this
    exact Prod.ext e1 e2
  · intro p hp
    simp only [target, toMaxCut, length_tgtP] at hp ⊢
    obtain ⟨h1, h2, h3⟩ := mem_tgtE.1 hp
    refine ⟨by omega, h2, by omega, fun h' => ?_⟩
    have := (mem_tgtE.1 h').1
    omega
  · change Cslib.Complexity.Karp.edgeGraph (tgtP n E).length (tgtE n E) = unitDiskGraph (tgtP n E)
    ext i j
    simp only [Cslib.Complexity.Karp.edgeGraph, unitDiskGraph, SimpleGraph.fromRel_adj]
    refine and_congr_right fun hij => ?_
    have hi : (i : ℕ) < numPts n E := length_tgtP (n := n) (E := E) ▸ i.isLt
    have hj : (j : ℕ) < numPts n E := length_tgtP (n := n) (E := E) ▸ j.isLt
    have hij' : (i : ℕ) ≠ j := fun h' => hij (Fin.ext h')
    rw [Fin.getElem_fin, Fin.getElem_fin, getElem_tgtP, getElem_tgtP, dist_toPt, dist_toPt,
      mem_tgtE, mem_tgtE]
    dsimp only
    have hs1 : Adj n E (lab n E i) (lab n E j) ↔ Adj n E (lab n E j) (lab n E i) :=
      ⟨adj_symm, adj_symm⟩
    unfold Adj at hs1
    constructor
    · rintro (⟨-, -, h⟩ | ⟨-, -, h⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · rcases Nat.lt_or_gt_of_ne hij' with h' | h'
        · exact Or.inl ⟨h', hj, h⟩
        · exact Or.inr ⟨h', hi, hs1.1 h⟩
      · rcases Nat.lt_or_gt_of_ne hij' with h' | h'
        · exact Or.inl ⟨h', hj, hs1.2 h⟩
        · exact Or.inr ⟨h', hi, h⟩
  · simp only [target, tgtK]
    omega

private theorem target_feasible_iff (hs : Src n E) (K : ℕ) :
    MaxCutFeasible (n, E, K) ↔ MaxCutFeasible (toMaxCut (target n E K)) := by
  simp only [toMaxCut, target, length_tgtP]
  exact maxCut_iff hs K

end MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs.Internal

-- The source instances: a well-formed SIMPLE MAX CUT instance of maximum degree 3 gives the
-- conditions `Src` of the layout once its vertices are renumbered by their rank among the
-- endpoints of its edges, so that the layout does not grow with isolated vertices.

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs.Internal

open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutFeasible)

variable {n K : ℕ} {E : List (ℕ × ℕ)}

-- Degrees

-- The other endpoint of an edge at `v`.
private def other (v : ℕ) (p : ℕ × ℕ) : ℕ :=
  if p.1 = v then p.2 else p.1

-- On a simple edge list, the degree of a vertex is its number of edges.
private theorem degree_eq_countP (hw : MaxCut.WellFormed (n, E, K)) (v : Fin n)
    {inst : Fintype ((edgeGraph n E).neighborSet v)} :
    @SimpleGraph.degree _ (edgeGraph n E) v inst = E.countP (atV v) := by
  classical
  obtain ⟨hnd, hes⟩ := hw
  set L := (E.filter (atV v)).map (other v) with hL
  have hmem : ∀ w : ℕ, w ∈ L ↔ ∃ h : w < n, (edgeGraph n E).Adj v ⟨w, h⟩ := by
    intro w
    simp only [hL, List.mem_map, List.mem_filter, edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
      Fin.ext_iff]
    constructor
    · rintro ⟨p, ⟨hp, hv⟩, rfl⟩
      obtain ⟨h1, h2, h3, -⟩ := hes p hp
      simp only [atV, Bool.or_eq_true, beq_iff_eq] at hv
      by_cases h : p.1 = (v : ℕ)
      · simp only [other, h, ite_true]
        exact ⟨h2, fun h' => h3 (h.trans h'), Or.inl (by rw [← h]; exact hp)⟩
      · have h' : p.2 = (v : ℕ) := hv.resolve_left h
        simp only [other, h, ite_false]
        exact ⟨h1, fun h'' => h h''.symm, Or.inr (by rw [← h']; exact hp)⟩
    · rintro ⟨hwn, hne, hvw | hwv⟩
      · exact ⟨((v : ℕ), w), ⟨hvw, by simp [atV]⟩, by simp [other]⟩
      · refine ⟨(w, (v : ℕ)), ⟨hwv, by simp [atV]⟩, ?_⟩
        simp only [other]
        rw [ite_eq_right fun h => hne h.symm]
  have hnodup : L.Nodup := by
    refine List.Nodup.map_on ?_ (hnd.filter _)
    intro p hp q hq hpq
    simp only [List.mem_filter, atV, Bool.or_eq_true, beq_iff_eq] at hp hq
    obtain ⟨-, -, -, hpr⟩ := hes p hp.1
    obtain ⟨-, -, -, hqr⟩ := hes q hq.1
    simp only [other] at hpq
    by_cases h1 : p.1 = (v : ℕ) <;> by_cases h2 : q.1 = (v : ℕ) <;>
      simp only [h1, h2, ite_true, ite_false] at hpq
    · exact Prod.ext (h1.trans h2.symm) hpq
    · have hq2 : q.2 = (v : ℕ) := hq.2.resolve_left h2
      exact absurd (show (p.2, p.1) ∈ E by rw [hpq, h1, ← hq2]; exact hq.1) hpr
    · have hp2 : p.2 = (v : ℕ) := hp.2.resolve_left h1
      exact absurd (show (q.2, q.1) ∈ E by rw [← hpq, h2, ← hp2]; exact hp.1) hqr
    · exact Prod.ext hpq ((hp.2.resolve_left h1).trans (hq.2.resolve_left h2).symm)
  have hmap : (@SimpleGraph.neighborFinset _ (edgeGraph n E) v inst).map
      ⟨Fin.val, Fin.val_injective⟩ = L.toFinset := by
    ext w
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk,
      List.mem_toFinset, hmem]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.isLt, hx⟩
    · rintro ⟨h, hadj⟩
      exact ⟨⟨w, h⟩, hadj, rfl⟩
  rw [← @SimpleGraph.card_neighborFinset_eq_degree _ _ v inst, ← Finset.card_map, hmap,
    List.toFinset_card_of_nodup hnodup, hL, List.length_map, List.countP_eq_length_filter]

-- The degree bound read on the endpoints of the edges.
private theorem degree_le_iff (hw : MaxCut.WellFormed (n, E, K))
    {inst : ∀ v, Fintype ((edgeGraph n E).neighborSet v)} :
    (∀ v, @SimpleGraph.degree _ (edgeGraph n E) v (inst v) ≤ 3) ↔
      ∀ e < E.length, ∀ σ, E.countP (atV (ep E e σ)) ≤ 3 := by
  constructor
  · intro h e he σ
    have hx := (hw.2 _ (List.getElem_mem he))
    have hlt : ep E e σ < n := by
      rw [ep_mem he]
      cases σ
      · exact hx.1
      · exact hx.2.1
    rw [← degree_eq_countP hw ⟨_, hlt⟩]
    exact h _
  · intro h v
    rw [degree_eq_countP hw v]
    by_contra hv
    obtain ⟨p, hp, hpv⟩ : ∃ p ∈ E, atV v p = true :=
      List.countP_pos_iff.1 (by omega)
    obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hp
    simp only [atV, Bool.or_eq_true, beq_iff_eq] at hpv
    rcases hpv with h1 | h1
    · have := h e he false
      rw [ep_mem he] at this
      simp only [Bool.cond_false, h1] at this
      omega
    · have := h e he true
      rw [ep_mem he] at this
      simp only [Bool.cond_true, h1] at this
      omega

-- A vertex with at most three edges uses ports `0`, `1`, `2` only.
private theorem pe_le_of_countP {e : ℕ} (he : e < E.length) {σ : Bool}
    (h : E.countP (atV (ep E e σ)) ≤ 3) : pe E e σ ≤ 2 := by
  have h1 : port E (e + 1) (ep E e σ) = pe E e σ + 1 := by
    rw [pe, port, port, List.take_add_one, List.countP_append, List.getElem?_eq_getElem he]
    simp [atV_ep he σ]
  have h2 : port E (e + 1) (ep E e σ) ≤ E.countP (atV (ep E e σ)) :=
    (List.take_sublist _ _).countP_le
  omega

private theorem src_of_wellFormed (hw : SimpleMaxCutDegreeThree.WellFormed (n, E, K)) :
    Src n E := by
  obtain ⟨hm, hd, -⟩ := hw
  have hc := (degree_le_iff hm).1 hd
  exact ⟨hm.1, hm.2, fun e he σ => pe_le_of_countP he (hc e he σ)⟩

-- Renumbering the vertices

-- The endpoints of the edges, and the rank of a vertex among them.
private def endpts (E : List (ℕ × ℕ)) : List ℕ :=
  E.flatMap fun p => [p.1, p.2]

private def rk (E : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  (endpts E).countP fun w => decide (w < v)

-- The edge list with every vertex renumbered by its rank.
private def renum (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E.map fun p => (rk E p.1, rk E p.2)

private theorem mem_endpts_fst {p : ℕ × ℕ} (hp : p ∈ E) : p.1 ∈ endpts E :=
  List.mem_flatMap.2 ⟨p, hp, by simp⟩

private theorem mem_endpts_snd {p : ℕ × ℕ} (hp : p ∈ E) : p.2 ∈ endpts E :=
  List.mem_flatMap.2 ⟨p, hp, by simp⟩

private theorem length_endpts : (endpts E).length = 2 * E.length := by
  simp [endpts, List.length_flatMap, List.map_const', Nat.mul_comm]

private theorem rk_lt {v : ℕ} (hv : v ∈ endpts E) : rk E v < 2 * E.length := by
  rw [← length_endpts, rk, List.countP_lt_length_iff]
  exact ⟨v, hv, by simp⟩

-- The rank is strictly increasing on the endpoints.
private theorem rk_lt_rk {v w : ℕ} (hv : v ∈ endpts E) (hvw : v < w) : rk E v < rk E w := by
  unfold rk
  have h1 : ∀ l : List ℕ, l.countP (fun x => decide (x < v)) +
      l.countP (fun x => decide (v ≤ x ∧ x < w)) = l.countP (fun x => decide (x < w)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.countP_cons, List.countP_cons, List.countP_cons]
      simp only [decide_eq_true_eq]
      split_ifs <;> omega
  have h1 := h1 (endpts E)
  have h2 : 0 < (endpts E).countP (fun x => decide (v ≤ x ∧ x < w)) :=
    List.countP_pos_iff.2 ⟨v, hv, by simp [hvw]⟩
  omega

private theorem rk_inj {v w : ℕ} (hv : v ∈ endpts E) (hw : w ∈ endpts E) (h : rk E v = rk E w) :
    v = w := by
  rcases lt_trichotomy v w with hvw | rfl | hvw
  · exact absurd h (rk_lt_rk hv hvw).ne
  · rfl
  · exact absurd h (rk_lt_rk hw hvw).ne'

private theorem length_renum : (renum E).length = E.length := List.length_map _

private theorem getElem_renum {e : ℕ} (he : e < (renum E).length) :
    (renum E)[e] = (rk E (E[e]'(length_renum (E := E) ▸ he)).1,
      rk E (E[e]'(length_renum (E := E) ▸ he)).2) := by
  simp [renum]

private theorem ep_renum {e : ℕ} (he : e < E.length) (σ : Bool) :
    ep (renum E) e σ = rk E (ep E e σ) := by
  rw [ep_mem he, ep_mem (length_renum (E := E) ▸ he), getElem_renum]
  cases σ <;> rfl

-- Renumbering keeps the ports.
private theorem pe_renum {e : ℕ} (he : e < E.length) (σ : Bool) :
    pe (renum E) e σ = pe E e σ := by
  have hx : ep E e σ ∈ endpts E := by
    rw [ep_mem he]
    cases σ
    · exact mem_endpts_fst (List.getElem_mem he)
    · exact mem_endpts_snd (List.getElem_mem he)
  unfold pe port
  rw [ep_renum he, renum, ← List.map_take, List.countP_map]
  refine List.countP_congr fun p hp => ?_
  have hpE : p ∈ E := List.mem_of_mem_take hp
  simp only [Function.comp_apply, atV, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro (h | h)
    · exact Or.inl (rk_inj (mem_endpts_fst hpE) hx h)
    · exact Or.inr (rk_inj (mem_endpts_snd hpE) hx h)
  · rintro (h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])

private theorem src_renum (hs : Src n E) : Src (2 * E.length) (renum E) := by
  refine ⟨?_, ?_, ?_⟩
  · refine List.Nodup.map_on (fun p hp q hq h => ?_) hs.nodup
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (rk_inj (mem_endpts_fst hp) (mem_endpts_fst hq) h.1)
      (rk_inj (mem_endpts_snd hp) (mem_endpts_snd hq) h.2)
  · intro p' hp'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
    obtain ⟨-, -, h3, h4⟩ := hs.bound p hp
    refine ⟨rk_lt (mem_endpts_fst hp), rk_lt (mem_endpts_snd hp),
      fun h => h3 (rk_inj (mem_endpts_fst hp) (mem_endpts_snd hp) h), fun h => h4 ?_⟩
    obtain ⟨q, hq, hqe⟩ := List.mem_map.1 h
    simp only [Prod.mk.injEq] at hqe
    have e1 := rk_inj (mem_endpts_fst hq) (mem_endpts_snd hp) hqe.1
    have e2 := rk_inj (mem_endpts_snd hq) (mem_endpts_fst hp) hqe.2
    rw [show (p.2, p.1) = q from Prod.ext e1.symm e2.symm]
    exact hq
  · intro e he σ
    rw [length_renum] at he
    rw [pe_renum he]
    exact hs.port_le e he σ

-- Renumbering keeps the cuts.
private theorem feasible_renum (hs : Src n E) :
    MaxCutFeasible (n, E, K) ↔ MaxCutFeasible (2 * E.length, renum E, K) := by
  classical
  rw [feasible_iff_countP, feasible_iff_countP]
  constructor
  · rintro ⟨S, -, hK⟩
    refine ⟨((endpts E).toFinset.filter (· ∈ S)).image (rk E), fun v hv => ?_, ?_⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
      exact rk_lt (List.mem_toFinset.1 (Finset.mem_filter.1 hw).1)
    · refine hK.trans_eq ?_
      rw [renum, List.countP_map]
      refine List.countP_congr fun p hp => ?_
      have key : ∀ x ∈ endpts E,
          rk E x ∈ ((endpts E).toFinset.filter (· ∈ S)).image (rk E) ↔ x ∈ S := by
        intro x hx
        simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
        constructor
        · rintro ⟨y, ⟨hy, hyS⟩, hxy⟩
          rw [← rk_inj hy hx hxy]
          exact hyS
        · intro hxS
          exact ⟨x, ⟨hx, hxS⟩, rfl⟩
      simp only [cutB, Function.comp_apply, decide_eq_true_eq, key _ (mem_endpts_fst hp),
        key _ (mem_endpts_snd hp)]
  · rintro ⟨S, -, hK⟩
    refine ⟨(Finset.range n).filter (fun v => rk E v ∈ S), fun v hv => ?_, ?_⟩
    · exact Finset.mem_range.1 (Finset.mem_filter.1 hv).1
    · refine hK.trans_eq ?_
      rw [renum, List.countP_map]
      refine List.countP_congr fun p hp => ?_
      obtain ⟨h1, h2, -⟩ := hs.bound p hp
      simp [cutB, Finset.mem_filter, h1, h2]

end MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs.Internal

-- The reduction written as a program over natural numbers, Booleans, pairs and lists: the number
-- of a point is decoded arithmetically and its coordinates computed directly, so that the program
-- is polynomial-time by the closure properties of `PolyRaw`. Each piece is proved equal to the
-- construction of the layout.

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs.Internal

variable {n K : ℕ} {E : List (ℕ × ℕ)}

-- Ports through positions

-- The port of `x` at edge `e`, counted along the positions of the edge list.
private def portN (E : List (ℕ × ℕ)) (e x : ℕ) : ℕ :=
  E.zipIdx.countP fun pj => decide (pj.2 < e) && atV x pj.1

private theorem countP_zipIdx_take (P : ℕ × ℕ → Bool) :
    ∀ (l : List (ℕ × ℕ)) (k e : ℕ),
      (l.zipIdx k).countP (fun pj => decide (pj.2 < k + e) && P pj.1) = (l.take e).countP P
  | [], _, _ => by simp
  | p :: l, k, 0 => by
    simp only [List.zipIdx_cons, List.countP_cons, Nat.add_zero, lt_self_iff_false,
      decide_false, Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero, List.take_zero,
      List.countP_nil]
    rw [List.countP_eq_zero]
    intro pj hpj
    have := List.le_snd_of_mem_zipIdx hpj
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro h
    omega
  | p :: l, k, e + 1 => by
    simp only [List.zipIdx_cons, List.countP_cons, List.take_succ_cons]
    have ih := countP_zipIdx_take P l (k + 1) e
    rw [show k + 1 + e = k + (e + 1) by omega] at ih
    rw [ih]
    simp

private theorem portN_eq (e x : ℕ) : portN E e x = port E e x := by
  have h := countP_zipIdx_take (atV x) E 0 e
  simp only [Nat.zero_add] at h
  exact h

-- Coordinates of a numbered point

private def vLeg (E : List (ℕ × ℕ)) (e : ℕ) (σ : Bool) (k : ℕ) : Bool :=
  decide (e < E.length) && decide (k < legLen E e σ)

private def vTrk (E : List (ℕ × ℕ)) (e j : ℕ) : Bool :=
  decide (e < E.length) && decide (j < len E e)

private def vApex (E : List (ℕ × ℕ)) (e f : ℕ) (σ : Bool) (q : ℕ) : Bool :=
  decide (Cross E e f σ) && decide (q < 4)

-- The coordinates of point `i` of the layout of `E` on `2 |E|` vertices.
private def clN (E : List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ :=
  if i < 2 * E.length then coord (2 * E.length) E (.vtx i)
  else if i < 2 * E.length + E.length * edgeSlots (2 * E.length) E then
    if (i - 2 * E.length) % edgeSlots (2 * E.length) E < legSlots E then
      if vLeg E ((i - 2 * E.length) / edgeSlots (2 * E.length) E) false
          ((i - 2 * E.length) % edgeSlots (2 * E.length) E) then
        coord (2 * E.length) E (.leg ((i - 2 * E.length) / edgeSlots (2 * E.length) E) false
          ((i - 2 * E.length) % edgeSlots (2 * E.length) E))
      else coord (2 * E.length) E (.park i)
    else if (i - 2 * E.length) % edgeSlots (2 * E.length) E < 2 * legSlots E then
      if vLeg E ((i - 2 * E.length) / edgeSlots (2 * E.length) E) true
          ((i - 2 * E.length) % edgeSlots (2 * E.length) E - legSlots E) then
        coord (2 * E.length) E (.leg ((i - 2 * E.length) / edgeSlots (2 * E.length) E) true
          ((i - 2 * E.length) % edgeSlots (2 * E.length) E - legSlots E))
      else coord (2 * E.length) E (.park i)
    else
      if vTrk E ((i - 2 * E.length) / edgeSlots (2 * E.length) E)
          ((i - 2 * E.length) % edgeSlots (2 * E.length) E - 2 * legSlots E) then
        coord (2 * E.length) E (.trk ((i - 2 * E.length) / edgeSlots (2 * E.length) E)
          ((i - 2 * E.length) % edgeSlots (2 * E.length) E - 2 * legSlots E))
      else coord (2 * E.length) E (.park i)
  else
    if vApex E ((i - 2 * E.length - E.length * edgeSlots (2 * E.length) E) / 8 / E.length)
        ((i - 2 * E.length - E.length * edgeSlots (2 * E.length) E) / 8 % E.length)
        (decide (4 ≤ (i - 2 * E.length - E.length * edgeSlots (2 * E.length) E) % 8))
        ((i - 2 * E.length - E.length * edgeSlots (2 * E.length) E) % 4) then
      coord (2 * E.length) E
        (.apex ((i - 2 * E.length - E.length * edgeSlots (2 * E.length) E) / 8 / E.length)
          ((i - 2 * E.length - E.length * edgeSlots (2 * E.length) E) / 8 % E.length)
          (decide (4 ≤ (i - 2 * E.length - E.length * edgeSlots (2 * E.length) E) % 8))
          ((i - 2 * E.length - E.length * edgeSlots (2 * E.length) E) % 4))
    else coord (2 * E.length) E (.park i)

private theorem clN_eq (i : ℕ) : clN E i = coord (2 * E.length) E (lab (2 * E.length) E i) := by
  have hcl : ∀ a : Lab, coord (2 * E.length) E (if Valid (2 * E.length) E a then a else .park i) =
      if Valid (2 * E.length) E a then coord (2 * E.length) E a
      else coord (2 * E.length) E (.park i) := fun a => by
    split_ifs <;> rfl
  unfold lab
  rw [hcl]
  unfold clN rawLab
  by_cases h1 : i < 2 * E.length
  · simp only [h1, ite_true]
    rw [ite_eq_left (show Valid (2 * E.length) E (.vtx i) from h1)]
  · by_cases h2 : i < 2 * E.length + E.length * edgeSlots (2 * E.length) E
    · by_cases h3 : (i - 2 * E.length) % edgeSlots (2 * E.length) E < legSlots E
      · simp [h1, h2, h3, Valid, vLeg]
      · by_cases h4 : (i - 2 * E.length) % edgeSlots (2 * E.length) E < 2 * legSlots E
        · simp [h1, h2, h3, h4, Valid, vLeg]
        · simp [h1, h2, h3, h4, Valid, vTrk]
    · simp [h1, h2, Valid, vApex]

-- Pairs at distance at most `1`

private def adjN (c d : ℕ × ℕ) : Bool :=
  decide (Nat.dist c.1 d.1 * Nat.dist c.1 d.1 + Nat.dist c.2 d.2 * Nat.dist c.2 d.2 ≤ 100)

private theorem dist_sq (x y : ℕ) :
    ((Nat.dist x y * Nat.dist x y : ℕ) : ℤ) = ((x : ℤ) - y) ^ 2 := by
  rcases le_total x y with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    push_cast [h]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h]
    push_cast [h]
    ring

private theorem adjN_iff (a b : Lab) : adjN (coord n E a) (coord n E b) = decide (Adj n E a b) := by
  unfold adjN
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  unfold Adj
  rw [← dist_sq, ← dist_sq]
  exact_mod_cast Iff.rfl

-- The target instance as a program

private def tgtPN (E : List (ℕ × ℕ)) : List (PlanarKMeans.RatCode × PlanarKMeans.RatCode) :=
  (List.range (numPts (2 * E.length) E)).map fun i => toPt (clN E i)

private def tgtEN (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range (numPts (2 * E.length) E)).flatMap fun a =>
    (List.range (numPts (2 * E.length) E)).flatMap fun b =>
      if decide (a < b) && adjN (clN E a) (clN E b) then [(a, b)] else []

private def tgtKN (E : List (ℕ × ℕ)) (K : ℕ) : ℕ :=
  K + ((List.range E.length).map fun e => legLen E e false + legLen E e true + len E e).sum +
    8 * (crosses E).length

private theorem tgtPN_eq : tgtPN E = tgtP (2 * E.length) E := by
  unfold tgtPN tgtP
  exact List.map_congr_left fun i _ => by rw [clN_eq]

private theorem flatMap_ite_singleton {β : Type} (p : ℕ → Bool) (f : ℕ → β) :
    ∀ l : List ℕ, (l.flatMap fun b => if p b then [f b] else []) = (l.filter p).map f
  | [] => rfl
  | b :: l => by
    rw [List.flatMap_cons, List.filter_cons, flatMap_ite_singleton p f l]
    cases p b <;> simp

private theorem tgtEN_eq : tgtEN E = tgtE (2 * E.length) E := by
  unfold tgtEN tgtE
  refine List.flatMap_congr fun a _ => ?_
  rw [flatMap_ite_singleton]
  congr 2
  funext b
  rw [clN_eq, clN_eq, adjN_iff]
  by_cases ha : a < b <;> simp [ha]

private theorem tgtKN_eq : tgtKN E K = tgtK E K := by
  simp only [tgtKN, tgtK, Nlen, Nat.add_sub_cancel]

-- Well-formedness of the source as a program

private def wfB (i : ℕ × List (ℕ × ℕ) × ℕ) : Bool :=
  (i.2.1.all fun p => i.2.1.count p == 1) &&
    (i.2.1.all fun p => decide (p.1 < i.1) && decide (p.2 < i.1) && decide (p.1 ≠ p.2) &&
      !(i.2.1.contains (p.2, p.1))) &&
    (i.2.1.all fun p => decide (i.2.1.countP (atV p.1) ≤ 3) &&
      decide (i.2.1.countP (atV p.2) ≤ 3)) &&
    decide (0 < i.2.2)

private theorem wfB_iff (i : ℕ × List (ℕ × ℕ) × ℕ) :
    wfB i = true ↔ SimpleMaxCutDegreeThree.WellFormed i := by
  obtain ⟨n, E, K⟩ := i
  have hnd : (E.all fun p => E.count p == 1) = true ↔ E.Nodup := by
    rw [List.nodup_iff_count_eq_one]
    simp
  have hbd : (E.all fun p => decide (p.1 < n) && decide (p.2 < n) && decide (p.1 ≠ p.2) &&
      !(E.contains (p.2, p.1))) = true ↔
      ∀ p ∈ E, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 ∧ (p.2, p.1) ∉ E := by
    simp [and_assoc]
  have hdg : (E.all fun p => decide (E.countP (atV p.1) ≤ 3) &&
      decide (E.countP (atV p.2) ≤ 3)) = true ↔
      ∀ e < E.length, ∀ σ, E.countP (atV (ep E e σ)) ≤ 3 := by
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h e he σ
      have := h _ (List.getElem_mem he)
      rw [ep_mem he]
      cases σ
      · exact this.1
      · exact this.2
    · intro h p hp
      obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hp
      have h0 := h e he false
      have h1 := h e he true
      rw [ep_mem he] at h0 h1
      exact ⟨h0, h1⟩
  simp only [wfB, Bool.and_eq_true, decide_eq_true_eq]
  rw [hnd, hbd, hdg]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨⟨h1, h2⟩, (degree_le_iff (K := K) ⟨h1, h2⟩).2 h3, h4⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, (degree_le_iff (K := K) ⟨h1, h2⟩).1 h3⟩, h4⟩

end MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs.Internal

-- The program of the reduction is raw polynomial-time: every piece is built from the closure
-- properties of `PolyRaw`, and the ranges it loops over are polynomial in the number of edges.

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs.Internal

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.PolyRaw
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan

variable {α : Type} [BitstringEncoding α]

-- Generic closure properties

-- `PolyRaw.ite` for a decidable proposition instead of a Boolean condition.
private theorem pIte {β : Type} [BitstringEncoding β] {c : α → Prop} [DecidablePred c]
    {f g : α → β} (hc : PolyRaw (fun a => decide (c a))) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => if c a then f a else g a) :=
  (PolyRaw.ite hc hf hg).congr fun a => by by_cases h : c a <;> simp [h]

-- The last element of a list, or a default: a left fold that keeps the latest element. Its value
-- is the default or an element of the list, so its encoding is no longer than the input's.
private theorem pLastD :
    PolyRaw (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => p.2.foldl (fun c a => (c, a).2) p.1) :=
  PolyRaw.foldl (f := fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2) snd Polynomial.X fun c l => by
    simp only [Polynomial.eval_X]
    induction l generalizing c with
    | nil =>
      simp only [List.foldl_nil, encode_pair, encode_nil, List.length_append, length_delimit,
        List.length_nil]
      omega
    | cons a l ih =>
      simp only [List.foldl_cons]
      refine (ih a).trans ?_
      simp only [encode_pair, encode_cons, List.length_append, length_delimit]
      omega

-- Reading position `k` of a list: the last element of its sublist of length at most one there.
private theorem foldl_take_one_drop (d : ℕ × ℕ) (l : List (ℕ × ℕ)) (k : ℕ) :
    ((l.drop k).take 1).foldl (fun c a => (c, a).2) d = l.getD k d := by
  rw [List.getD_eq_getElem?_getD, ← List.head?_drop]
  cases l.drop k with
  | nil => rfl
  | cons x t => rfl

private theorem length_flatMap_ite {β : Type} (q : β → Bool) :
    ∀ l : List β, (l.flatMap fun b => if q b then [true] else []).length = l.countP q
  | [] => rfl
  | b :: l => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_ite q l, List.countP_cons]
    cases q b <;> simp [Nat.add_comm]

private theorem pCountP {β : Type} [BitstringEncoding β] {l : α → List β} {p : α × β → Bool}
    (hl : PolyRaw l) (hp : PolyRaw p) : PolyRaw (fun a => (l a).countP fun b => p (a, b)) := by
  have h := listFlatMap (h := l) (f := fun a b => if p (a, b) then [true] else []) hl
    (PolyRaw.ite hp (singleton (const true)) nil)
  exact (comp h length).congr fun a => length_flatMap_ite _ _

private theorem pAll {β : Type} [BitstringEncoding β] {l : α → List β} {p : α × β → Bool}
    (hl : PolyRaw l) (hp : PolyRaw p) : PolyRaw (fun a => (l a).all fun b => p (a, b)) := by
  have h := comp (pair (pCountP hl (boolOp (fun b _ => !b) hp hp)) (const 0)) natEq
  refine h.congr fun a => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.countP_eq_zero, List.all_eq_true]
  simp

-- Ports and columns

section Source

variable {Ef : α → List (ℕ × ℕ)} {ef ff xf : α → ℕ} {σf : α → Bool}

private theorem pEp (hE : PolyRaw Ef) (he : PolyRaw ef) (hσ : PolyRaw σf) :
    PolyRaw (fun a => ep (Ef a) (ef a) (σf a)) :=
  have h : PolyRaw (fun p : List (ℕ × ℕ) × ℕ => p.1.getD p.2 (0, 0)) :=
    ((PolyRaw.pair (PolyRaw.const (0, 0)) PolyRaw.dropTakeOne).comp pLastD).congr fun p =>
      foldl_take_one_drop (0, 0) p.1 p.2
  have hg := comp (pair hE he) h
  (PolyRaw.ite hσ (comp hg snd) (comp hg fst)).congr fun a => by
    unfold ep
    cases σf a <;> rfl

private theorem pAtV {pf : α → ℕ × ℕ} (hx : PolyRaw xf) (hp : PolyRaw pf) :
    PolyRaw (fun a => atV (xf a) (pf a)) :=
  (boolOp Bool.or (comp (pair (comp hp fst) hx) natEq)
    (comp (pair (comp hp snd) hx) natEq)).congr fun a => by
    rw [Bool.eq_iff_iff]
    simp [atV]

private theorem pPortN (hE : PolyRaw Ef) (he : PolyRaw ef) (hx : PolyRaw xf) :
    PolyRaw (fun a => portN (Ef a) (ef a) (xf a)) :=
  (pCountP (l := fun a => (Ef a).zipIdx)
    (p := fun q : α × ((ℕ × ℕ) × ℕ) => decide (q.2.2 < ef q.1) && atV (xf q.1) q.2.1)
    (comp hE zipIdx) (boolOp Bool.and (comp (pair (comp snd snd) (comp fst he)) natLt)
      (pAtV (comp fst hx) (comp snd fst)))).congr fun _ => rfl

private theorem pPe (hE : PolyRaw Ef) (he : PolyRaw ef) (hσ : PolyRaw σf) :
    PolyRaw (fun a => pe (Ef a) (ef a) (σf a)) :=
  (pPortN hE he (pEp hE he hσ)).congr fun _ => portN_eq _ _

private theorem pCol (hE : PolyRaw Ef) (he : PolyRaw ef) (hσ : PolyRaw σf) :
    PolyRaw (fun a => col (Ef a) (ef a) (σf a)) :=
  (natAdd (natAdd (natMul (const 12) (pEp hE he hσ)) (natMul (const 3) (pPe hE he hσ)))
    (const 3)).congr fun _ => rfl

private theorem pHgt (he : PolyRaw ef) : PolyRaw (fun a => hgt (ef a)) :=
  (natAdd (natMul (const 3) he) (const 7)).congr fun _ => rfl

private theorem pStubLen {pf : α → ℕ} (hp : PolyRaw pf) : PolyRaw (fun a => stubLen (pf a)) :=
  (pIte (c := fun a => pf a = 1) (comp (pair hp (const 1)) natEq) (const 0) (const 3)).congr
    fun _ => rfl

private theorem pLo (hE : PolyRaw Ef) (he : PolyRaw ef) : PolyRaw (fun a => lo (Ef a) (ef a)) :=
  (pIte (c := fun a => col (Ef a) (ef a) false ≤ col (Ef a) (ef a) true)
    (comp (pair (pCol hE he (const false)) (pCol hE he (const true))) BinaryNatArith.natLe_raw)
    (pCol hE he (const false)) (pCol hE he (const true))).congr fun _ => (min_def _ _).symm

private theorem pHi (hE : PolyRaw Ef) (he : PolyRaw ef) : PolyRaw (fun a => hi (Ef a) (ef a)) :=
  (pIte (c := fun a => col (Ef a) (ef a) false ≤ col (Ef a) (ef a) true)
    (comp (pair (pCol hE he (const false)) (pCol hE he (const true))) BinaryNatArith.natLe_raw)
    (pCol hE he (const true)) (pCol hE he (const false))).congr fun _ => (max_def _ _).symm

private theorem pLen (hE : PolyRaw Ef) (he : PolyRaw ef) : PolyRaw (fun a => len (Ef a) (ef a)) :=
  (natSub (pHi hE he) (pLo hE he)).congr fun _ => rfl

private theorem pLegLen (hE : PolyRaw Ef) (he : PolyRaw ef) (hσ : PolyRaw σf) :
    PolyRaw (fun a => legLen (Ef a) (ef a) (σf a)) :=
  (natAdd (pHgt he) (pStubLen (pPe hE he hσ))).congr fun _ => rfl

private theorem pCross (hE : PolyRaw Ef) (he : PolyRaw ef) (hf : PolyRaw ff) (hσ : PolyRaw σf) :
    PolyRaw (fun a => decide (Cross (Ef a) (ef a) (ff a) (σf a))) :=
  (boolOp Bool.and (boolOp Bool.and (boolOp Bool.and (comp (pair he hf) natLt)
    (comp (pair hf (comp hE length)) natLt)) (comp (pair (pLo hE he) (pCol hE hf hσ)) natLt))
    (comp (pair (pCol hE hf hσ) (pHi hE he)) natLt)).congr fun a => by
    simp [Cross, Bool.and_assoc]

end Source

-- Coordinates

section Coordinates

variable {Ef : α → List (ℕ × ℕ)} {nf ef ff kf : α → ℕ} {σf : α → Bool}

private theorem pLegSlots (hE : PolyRaw Ef) : PolyRaw (fun a => legSlots (Ef a)) :=
  (natAdd (natMul (const 3) (comp hE length)) (const 10)).congr fun _ => rfl

private theorem pEdgeSlots (hn : PolyRaw nf) (hE : PolyRaw Ef) :
    PolyRaw (fun a => edgeSlots (nf a) (Ef a)) :=
  (natAdd (natMul (const 2) (pLegSlots hE)) (natAdd (natMul (const 12) hn) (const 12))).congr
    fun _ => rfl

private theorem pNumPts (hn : PolyRaw nf) (hE : PolyRaw Ef) :
    PolyRaw (fun a => numPts (nf a) (Ef a)) :=
  (natAdd (natAdd hn (natMul (comp hE length) (pEdgeSlots hn hE)))
    (natMul (const 8) (natMul (comp hE length) (comp hE length)))).congr fun _ => rfl

private theorem pCoordVtx (hk : PolyRaw kf) :
    PolyRaw (fun a => coord (nf a) (Ef a) (.vtx (kf a))) :=
  (pair (natAdd (natMul (const 120) hk) (const 60)) (const 0)).congr fun _ => rfl

private theorem pCoordPark (hn : PolyRaw nf) (hk : PolyRaw kf) :
    PolyRaw (fun a => coord (nf a) (Ef a) (.park (kf a))) :=
  (pair (natAdd (natAdd (natMul (const 120) hn) (const 200)) (natMul (const 20) hk))
    (const 0)).congr fun _ => rfl

private theorem pCoordLeg (hE : PolyRaw Ef) (he : PolyRaw ef) (hσ : PolyRaw σf) (hk : PolyRaw kf) :
    PolyRaw (fun a => coord (nf a) (Ef a) (.leg (ef a) (σf a) (kf a))) := by
  have hp := pPe hE he hσ
  have hx := pEp hE he hσ
  exact (pIte (c := fun a => kf a < stubLen (pe (Ef a) (ef a) (σf a)))
    (comp (pair hk (pStubLen hp)) natLt)
    (pair (pIte (c := fun a => pe (Ef a) (ef a) (σf a) = 0) (comp (pair hp (const 0)) natEq)
      (natSub (natAdd (natMul (const 120) hx) (const 50)) (natMul (const 10) hk))
      (natAdd (natAdd (natMul (const 120) hx) (const 70)) (natMul (const 10) hk))) (const 0))
    (pair (natMul (const 10) (pCol hE he hσ))
      (natMul (const 10) (natSub (natAdd hk (const 1)) (pStubLen hp))))).congr fun _ => rfl

private theorem pCoordTrk (hE : PolyRaw Ef) (he : PolyRaw ef) (hk : PolyRaw kf) :
    PolyRaw (fun a => coord (nf a) (Ef a) (.trk (ef a) (kf a))) :=
  (pair (natAdd (natAdd (natMul (const 10) (pLo hE he)) (natMul (const 10) hk)) (const 5))
    (natAdd (natMul (const 10) (pHgt he)) (const 5))).congr fun _ => rfl

private theorem pCoordApex (hE : PolyRaw Ef) (he : PolyRaw ef) (hf : PolyRaw ff) (hσ : PolyRaw σf)
    (hk : PolyRaw kf) :
    PolyRaw (fun a => coord (nf a) (Ef a) (.apex (ef a) (ff a) (σf a) (kf a))) :=
  (pair (natSub (natAdd (natMul (const 10) (pCol hE hf hσ))
      (natMul (const 12) (comp (pair hk (const 2)) BinaryNatArith.natMod_raw))) (const 6))
    (natSub (natAdd (natMul (const 10) (pHgt he)) (natMul (const 12) (natDiv hk (const 2))))
      (const 1))).congr fun _ => rfl

private theorem pVLeg (hE : PolyRaw Ef) (he : PolyRaw ef) (hσ : PolyRaw σf) (hk : PolyRaw kf) :
    PolyRaw (fun a => vLeg (Ef a) (ef a) (σf a) (kf a)) :=
  (boolOp Bool.and (comp (pair he (comp hE length)) natLt)
    (comp (pair hk (pLegLen hE he hσ)) natLt)).congr fun _ => rfl

private theorem pVTrk (hE : PolyRaw Ef) (he : PolyRaw ef) (hk : PolyRaw kf) :
    PolyRaw (fun a => vTrk (Ef a) (ef a) (kf a)) :=
  (boolOp Bool.and (comp (pair he (comp hE length)) natLt)
    (comp (pair hk (pLen hE he)) natLt)).congr fun _ => rfl

private theorem pVApex (hE : PolyRaw Ef) (he : PolyRaw ef) (hf : PolyRaw ff) (hσ : PolyRaw σf)
    (hk : PolyRaw kf) : PolyRaw (fun a => vApex (Ef a) (ef a) (ff a) (σf a) (kf a)) :=
  (boolOp Bool.and (pCross hE he hf hσ) (comp (pair hk (const 4)) natLt)).congr fun _ => rfl

end Coordinates

-- The points and the pairs of the target

private theorem pClN : PolyRaw (fun p : List (ℕ × ℕ) × ℕ => clN p.1 p.2) := by
  have hE : PolyRaw (fun p : List (ℕ × ℕ) × ℕ => p.1) := fst
  have hi : PolyRaw (fun p : List (ℕ × ℕ) × ℕ => p.2) := snd
  have hm : PolyRaw (fun p : List (ℕ × ℕ) × ℕ => p.1.length) := comp fst length
  have hn : PolyRaw (fun p : List (ℕ × ℕ) × ℕ => 2 * p.1.length) := natMul (const 2) hm
  have hS := pEdgeSlots hn hE
  have hV := pLegSlots hE
  have ht := natSub hi hn
  have he := natDiv ht hS
  have hr := comp (pair ht hS) BinaryNatArith.natMod_raw
  have hr1 := natSub hr hV
  have hr2 := natSub hr (natMul (const 2) hV)
  have hu := natSub ht (natMul hm hS)
  have hea := natDiv (natDiv hu (const 8)) hm
  have hfa := comp (pair (natDiv hu (const 8)) hm) BinaryNatArith.natMod_raw
  have hσa := comp (pair (const 4) (comp (pair hu (const 8)) BinaryNatArith.natMod_raw))
    BinaryNatArith.natLe_raw
  have hqa := comp (pair hu (const 4)) BinaryNatArith.natMod_raw
  have hpark := pCoordPark (Ef := fun p : List (ℕ × ℕ) × ℕ => p.1) hn hi
  exact (pIte (c := fun p : List (ℕ × ℕ) × ℕ => p.2 < 2 * p.1.length) (comp (pair hi hn) natLt)
    (pCoordVtx (nf := fun p : List (ℕ × ℕ) × ℕ => 2 * p.1.length) (Ef := fun p => p.1) hi)
    (pIte (c := fun p : List (ℕ × ℕ) × ℕ =>
        p.2 < 2 * p.1.length + p.1.length * edgeSlots (2 * p.1.length) p.1)
      (comp (pair hi (natAdd hn (natMul hm hS))) natLt)
      (pIte (c := fun p : List (ℕ × ℕ) × ℕ =>
          (p.2 - 2 * p.1.length) % edgeSlots (2 * p.1.length) p.1 < legSlots p.1)
        (comp (pair hr hV) natLt)
        (PolyRaw.ite (pVLeg hE he (const false) hr)
          (pCoordLeg (nf := fun p : List (ℕ × ℕ) × ℕ => 2 * p.1.length) hE he (const false) hr)
          hpark)
        (pIte (c := fun p : List (ℕ × ℕ) × ℕ =>
            (p.2 - 2 * p.1.length) % edgeSlots (2 * p.1.length) p.1 < 2 * legSlots p.1)
          (comp (pair hr (natMul (const 2) hV)) natLt)
          (PolyRaw.ite (pVLeg hE he (const true) hr1)
            (pCoordLeg (nf := fun p : List (ℕ × ℕ) × ℕ => 2 * p.1.length) hE he (const true) hr1)
            hpark)
          (PolyRaw.ite (pVTrk hE he hr2)
            (pCoordTrk (nf := fun p : List (ℕ × ℕ) × ℕ => 2 * p.1.length) hE he hr2) hpark)))
      (PolyRaw.ite (pVApex hE hea hfa hσa hqa)
        (pCoordApex (nf := fun p : List (ℕ × ℕ) × ℕ => 2 * p.1.length) hE hea hfa hσa hqa)
        hpark))).congr fun _ => rfl

private theorem pAdjN {cf df : α → ℕ × ℕ} (hc : PolyRaw cf) (hd : PolyRaw df) :
    PolyRaw (fun a => adjN (cf a) (df a)) := by
  have hx := natAdd (natSub (comp hc fst) (comp hd fst)) (natSub (comp hd fst) (comp hc fst))
  have hy := natAdd (natSub (comp hc snd) (comp hd snd)) (natSub (comp hd snd) (comp hc snd))
  exact (comp (pair (natAdd (natMul hx hx) (natMul hy hy)) (const 100))
    BinaryNatArith.natLe_raw).congr fun _ => rfl

private theorem pToPt {cf : α → ℕ × ℕ} (hc : PolyRaw cf) : PolyRaw (fun a => toPt (cf a)) :=
  (pair (pair (pair (comp hc fst) (const 0)) (const 10))
    (pair (pair (comp hc snd) (const 0)) (const 10))).congr fun _ => rfl

-- The number of points is polynomial in the number of edges.
private theorem numPts_le (E : List (ℕ × ℕ)) :
    numPts (2 * E.length) E ≤
      (Polynomial.C 38 * Polynomial.X ^ 2 + Polynomial.C 34 * Polynomial.X).eval
        (bitEncode E).length := by
  have hm := PolyRaw.length_le_encode_list E
  simp only [numPts, edgeSlots, legSlots, trkSlots, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  nlinarith [hm]

private theorem pRangePts :
    PolyRaw (fun E : List (ℕ × ℕ) => List.range (numPts (2 * E.length) E)) :=
  PolyRaw.range (pNumPts (natMul (const 2) length) PolyRaw.id) _ numPts_le

private theorem pTgtPN : PolyRaw tgtPN :=
  (listMap (f := fun E i => toPt (clN E i)) pRangePts (pToPt pClN)).congr fun _ => rfl

private theorem pTgtEN : PolyRaw tgtEN := by
  have hin : PolyRaw (fun q : (List (ℕ × ℕ) × ℕ) × ℕ =>
      if decide (q.1.2 < q.2) && adjN (clN q.1.1 q.1.2) (clN q.1.1 q.2) then [(q.1.2, q.2)]
      else []) :=
    PolyRaw.ite (boolOp Bool.and (comp (pair (comp fst snd) snd) natLt)
      (pAdjN (comp fst pClN) (comp (pair (comp fst fst) snd) pClN)))
      (singleton (pair (comp fst snd) snd)) nil
  have hr1 := comp (fst (α := List (ℕ × ℕ)) (β := ℕ)) pRangePts
  have hinner := listFlatMap (h := fun p : List (ℕ × ℕ) × ℕ =>
      List.range (numPts (2 * p.1.length) p.1))
    (f := fun p b => if decide (p.2 < b) && adjN (clN p.1 p.2) (clN p.1 b) then [(p.2, b)]
      else []) hr1 hin
  exact (listFlatMap (h := fun E : List (ℕ × ℕ) => List.range (numPts (2 * E.length) E))
    (f := fun E a => (List.range (numPts (2 * E.length) E)).flatMap fun b =>
      if decide (a < b) && adjN (clN E a) (clN E b) then [(a, b)] else [])
    pRangePts hinner).congr fun _ => rfl

-- The cut bound

private theorem filter_bools_map (p : Bool → Bool) (g : Bool → ℕ × ℕ × Bool) :
    ([false, true].filter p).map g =
      (if p false then [g false] else []) ++ (if p true then [g true] else []) := by
  cases h0 : p false <;> cases h1 : p true <;> simp [List.filter, h0, h1]

private theorem pCrosses : PolyRaw crosses := by
  have hc : ∀ b : Bool, PolyRaw (fun q : (List (ℕ × ℕ) × ℕ) × ℕ =>
      if decide (Cross q.1.1 q.1.2 q.2 b) then [(q.1.2, q.2, b)] else []) := fun b =>
    PolyRaw.ite (pCross (comp fst fst) (comp fst snd) snd (const b))
      (singleton (pair (comp fst snd) (pair snd (const b)))) nil
  have hr1 := comp (fst (α := List (ℕ × ℕ)) (β := ℕ)) (rangeLength (α := ℕ × ℕ))
  have hin := listFlatMap (h := fun p : List (ℕ × ℕ) × ℕ => List.range p.1.length)
    (f := fun p f => (if decide (Cross p.1 p.2 f false) then [(p.2, f, false)] else []) ++
      (if decide (Cross p.1 p.2 f true) then [(p.2, f, true)] else []))
    hr1 (append (hc false) (hc true))
  refine (listFlatMap (h := fun E : List (ℕ × ℕ) => List.range E.length)
    (f := fun E e => (List.range E.length).flatMap fun f =>
      (if decide (Cross E e f false) then [(e, f, false)] else []) ++
        (if decide (Cross E e f true) then [(e, f, true)] else []))
    rangeLength hin).congr fun E => ?_
  unfold crosses
  refine List.flatMap_congr fun e _ => List.flatMap_congr fun f _ => ?_
  exact (filter_bools_map (fun σ => decide (Cross E e f σ)) (fun σ => (e, f, σ))).symm

private theorem pTgtKN : PolyRaw (fun p : List (ℕ × ℕ) × ℕ => tgtKN p.1 p.2) := by
  have hE := comp (fst (α := List (ℕ × ℕ) × ℕ) (β := ℕ)) (fst (α := List (ℕ × ℕ)) (β := ℕ))
  have he := snd (α := List (ℕ × ℕ) × ℕ) (β := ℕ)
  have h0 := pLegLen hE he (const (α := (List (ℕ × ℕ) × ℕ) × ℕ) false)
  have h1 := pLegLen hE he (const (α := (List (ℕ × ℕ) × ℕ) × ℕ) true)
  have h2 := pLen hE he
  have hr1 := comp (fst (α := List (ℕ × ℕ)) (β := ℕ)) (rangeLength (α := ℕ × ℕ))
  have hl : PolyRaw (fun p : List (ℕ × ℕ) × ℕ =>
      (List.range p.1.length).map fun e => legLen p.1 e false + legLen p.1 e true + len p.1 e) :=
    listMap (h := fun p : List (ℕ × ℕ) × ℕ => List.range p.1.length)
      (f := fun p e => legLen p.1 e false + legLen p.1 e true + len p.1 e) hr1
      (natAdd (natAdd h0 h1) h2)
  have hsum : PolyRaw (fun l : List ℕ => l.sum) := by
    refine ⟨_, Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame,
      fun l => ?_⟩
    simp [Partition.reduceToSubsetSum, bitDecode_bitEncode, Cslib.Complexity.Karp.encodeSS]
  exact (natAdd (natAdd snd (comp hl hsum))
    (natMul (const 8) (comp (comp fst pCrosses) length))).congr fun _ => rfl

-- Renumbering and well-formedness

private theorem pEndpts : PolyRaw endpts :=
  (listFlatMap (f := fun _ p => [p.1, p.2]) PolyRaw.id
    (cons (comp snd fst) (singleton (comp snd snd)))).congr fun _ => rfl

private theorem pRk : PolyRaw (fun p : List (ℕ × ℕ) × ℕ => rk p.1 p.2) :=
  (pCountP (l := fun p : List (ℕ × ℕ) × ℕ => endpts p.1)
    (p := fun q => decide (q.2 < q.1.2)) (comp fst pEndpts)
    (comp (pair snd (comp fst snd)) natLt)).congr fun _ => rfl

private theorem pRenum : PolyRaw renum :=
  (listMap (f := fun E p => (rk E p.1, rk E p.2)) PolyRaw.id
    (pair (comp (pair fst (comp snd fst)) pRk) (comp (pair fst (comp snd snd)) pRk))).congr
    fun _ => rfl

private theorem pBeqPair {uf vf : α → ℕ × ℕ} (hu : PolyRaw uf) (hv : PolyRaw vf) :
    PolyRaw (fun a => uf a == vf a) :=
  (boolOp Bool.and (comp (pair (comp hu fst) (comp hv fst)) natEq)
    (comp (pair (comp hu snd) (comp hv snd)) natEq)).congr fun a => by
    rw [Bool.eq_iff_iff]
    simp [Prod.ext_iff]

private theorem pWfB : PolyRaw wfB := by
  have hE := comp (snd (α := ℕ) (β := List (ℕ × ℕ) × ℕ)) (fst (α := List (ℕ × ℕ)) (β := ℕ))
  have hE1 := comp (fst (α := ℕ × List (ℕ × ℕ) × ℕ) (β := ℕ × ℕ)) hE
  have hq2 := snd (α := ℕ × List (ℕ × ℕ) × ℕ) (β := ℕ × ℕ)
  have hq21 := comp hq2 (fst (α := ℕ) (β := ℕ))
  have hq22 := comp hq2 (snd (α := ℕ) (β := ℕ))
  have hq11 := comp (fst (α := ℕ × List (ℕ × ℕ) × ℕ) (β := ℕ × ℕ))
    (fst (α := ℕ) (β := List (ℕ × ℕ) × ℕ))
  -- Every edge occurs once.
  have h1 : PolyRaw (fun i : ℕ × List (ℕ × ℕ) × ℕ => i.2.1.all fun p => i.2.1.count p == 1) := by
    have hu := snd (α := (ℕ × List (ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (β := ℕ × ℕ)
    have hv := comp (fst (α := (ℕ × List (ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (β := ℕ × ℕ)) hq2
    have hc : PolyRaw (fun q : (ℕ × List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.1.2.1.count q.2 == 1) := by
      have h := pCountP (l := fun q : (ℕ × List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.1.2.1)
        (p := fun r => r.2 == r.1.2) hE1 (pBeqPair hu hv)
      refine (comp (pair h (const 1)) natEq).congr fun q => ?_
      rw [List.count, Bool.eq_iff_iff]
      simp
    exact pAll (p := fun q => q.1.2.1.count q.2 == 1) hE hc
  -- Endpoints in range, no loops, no reversed pairs.
  have h2 : PolyRaw (fun i : ℕ × List (ℕ × ℕ) × ℕ =>
      i.2.1.all fun p => decide (p.1 < i.1) && decide (p.2 < i.1) && decide (p.1 ≠ p.2) &&
        !(i.2.1.contains (p.2, p.1))) := by
    have hrev : PolyRaw (fun q : (ℕ × List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
        !(q.1.2.1.contains (q.2.2, q.2.1))) := by
      have hu := snd (α := (ℕ × List (ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (β := ℕ × ℕ)
      have hv := comp (fst (α := (ℕ × List (ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (β := ℕ × ℕ))
        (pair hq22 hq21)
      have h := pCountP (l := fun q : (ℕ × List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.1.2.1)
        (p := fun r => r.2 == (r.1.2.2, r.1.2.1)) hE1 (pBeqPair hu hv)
      refine (comp (pair h (const 0)) natEq).congr fun q => ?_
      rw [Bool.eq_iff_iff]
      simp only [Bool.not_eq_true', decide_eq_true_eq, List.countP_eq_zero, beq_iff_eq]
      constructor
      · intro h
        cases hc : q.1.2.1.contains (q.2.2, q.2.1)
        · rfl
        · exact absurd rfl (h _ (List.contains_iff_mem.1 hc))
      · intro h r hr he
        rw [he] at hr
        have := List.contains_iff_mem.2 hr
        rw [h] at this
        exact absurd this (by decide)
    have hne : PolyRaw (fun q : (ℕ × List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => decide (q.2.1 ≠ q.2.2)) :=
      (boolOp (fun b _ => !b) (comp (pair hq21 hq22) natEq) (comp (pair hq21 hq22) natEq)).congr
        fun q => by simp
    exact pAll (p := fun q => decide (q.2.1 < q.1.1) && decide (q.2.2 < q.1.1) &&
        decide (q.2.1 ≠ q.2.2) && !(q.1.2.1.contains (q.2.2, q.2.1))) hE
      (boolOp Bool.and (boolOp Bool.and (boolOp Bool.and (comp (pair hq21 hq11) natLt)
        (comp (pair hq22 hq11) natLt)) hne) hrev)
  -- Every endpoint lies on at most three edges.
  have h3 : PolyRaw (fun i : ℕ × List (ℕ × ℕ) × ℕ =>
      i.2.1.all fun p => decide (i.2.1.countP (atV p.1) ≤ 3) &&
        decide (i.2.1.countP (atV p.2) ≤ 3)) := by
    have hd : ∀ g : (ℕ × List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) → ℕ, PolyRaw g →
        PolyRaw (fun q : (ℕ × List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
          decide (q.1.2.1.countP (atV (g q)) ≤ 3)) := fun g hg => by
      have hg1 := comp (fst (α := (ℕ × List (ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (β := ℕ × ℕ)) hg
      have hw := snd (α := (ℕ × List (ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (β := ℕ × ℕ)
      exact comp (pair (pCountP (l := fun q : (ℕ × List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.1.2.1)
        (p := fun r => atV (g r.1) r.2) hE1 (pAtV hg1 hw)) (const 3)) BinaryNatArith.natLe_raw
    exact pAll (p := fun q => decide (q.1.2.1.countP (atV q.2.1) ≤ 3) &&
        decide (q.1.2.1.countP (atV q.2.2) ≤ 3)) hE
      (boolOp Bool.and (hd (fun q => q.2.1) hq21) (hd (fun q => q.2.2) hq22))
  have hK := comp (snd (α := ℕ) (β := List (ℕ × ℕ) × ℕ)) (snd (α := List (ℕ × ℕ)) (β := ℕ))
  exact (boolOp Bool.and (boolOp Bool.and (boolOp Bool.and h1 h2) h3)
    (comp (pair (const 0) hK) natLt)).congr fun _ => rfl

end MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs.Internal

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open Internal

-- Source: derived here (the drawing, its crossing triangles and the proofs).
--
-- The reduction goes through SIMPLE MAX CUT on graphs of maximum degree 3. A well-formed instance
-- is drawn as a unit disk graph (`Internal.target`): its vertices are renumbered by rank among the
-- endpoints of the edges and the vertex of rank `r` is put at `(12 r + 6, 0)`, each edge becomes a
-- path of unit steps with an odd number of edges, and every crossing of two paths gets four
-- triangles. A cut has at most all edges of a path but one,
-- plus one when the ends of the path are separated, and at most two sides of each triangle, and
-- both bounds are reached together (`Internal.maxCut_iff`). The edge list of the drawing is the
-- list of all pairs of points at distance at most `1`. Malformed and undecodable inputs go to the
-- instance `([], [], 0)`, which is malformed.
private def redInst (i : SimpleMaxCutDegreeThreeInstance) : MaxCutUnitDiskGraphsInstance :=
  if wfB i then (tgtPN (renum i.2.1), tgtEN (renum i.2.1), tgtKN (renum i.2.1) i.2.2)
  else ([], [], 0)

private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := SimpleMaxCutDegreeThreeInstance) x).elim ([], [], 0) redInst)

private theorem polyReduce : IsPolyTime reduce := by
  have hc : PolyCanonical SimpleMaxCutDegreeThreeInstance :=
    polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
        polyCanonical_nat)) polyCanonical_nat)
  have hd : FrameLoop.PolyDecodable SimpleMaxCutDegreeThreeInstance :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
        FrameLoop.polyDecodable_nat)
  have hr : PolyRaw redInst := by
    have hE := PolyRaw.comp (PolyRaw.comp (PolyRaw.snd (α := ℕ) (β := List (ℕ × ℕ) × ℕ))
      (PolyRaw.fst (α := List (ℕ × ℕ)) (β := ℕ))) pRenum
    have hK := PolyRaw.comp (PolyRaw.snd (α := ℕ) (β := List (ℕ × ℕ) × ℕ))
      (PolyRaw.snd (α := List (ℕ × ℕ)) (β := ℕ))
    exact PolyRaw.ite pWfB (PolyRaw.pair (PolyRaw.comp hE pTgtPN)
      (PolyRaw.pair (PolyRaw.comp hE pTgtEN) (PolyRaw.comp (PolyRaw.pair hE hK) pTgtKN)))
      (PolyRaw.const _)
  exact MetaMathlibExt.ComplexityTheory.IsPolyTime.comp
    (PolyRaw.decodeElim hc hd hr (([], [], 0) : MaxCutUnitDiskGraphsInstance)) polyEncode

-- On a well-formed source, the reduction is the drawing of the renumbered graph.
private theorem redInst_of_wf {i : SimpleMaxCutDegreeThreeInstance}
    (hw : SimpleMaxCutDegreeThree.WellFormed i) :
    redInst i = target (2 * (renum i.2.1).length) (renum i.2.1) i.2.2 := by
  rw [redInst, ite_eq_left ((wfB_iff i).2 hw), tgtPN_eq, tgtEN_eq, tgtKN_eq]
  rfl

private theorem malformed_false :
    maxCutUnitDiskGraphsDec (bitEncode (([], [], 0) : MaxCutUnitDiskGraphsInstance)) = false := by
  simp [maxCutUnitDiskGraphsDec, bitDecode_bitEncode, MaxCutUnitDiskGraphs.WellFormed]

private theorem simpleMaxCutDegreeThree_polyManyOneRed_maxCutUnitDiskGraphs :
    Cslib.Complexity.PolyManyOneRed simpleMaxCutDegreeThreeDec maxCutUnitDiskGraphsDec := by
  refine ⟨reduce, polyReduce, fun x => ?_⟩
  cases hx : bitDecode (α := SimpleMaxCutDegreeThreeInstance) x with
  | none =>
    simp only [reduce, hx, Option.elim_none, malformed_false]
    simp [simpleMaxCutDegreeThreeDec, hx]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [reduce, hx, Option.elim_some]
    by_cases hw : SimpleMaxCutDegreeThree.WellFormed (n, E, K)
    · have hs := src_renum (src_of_wellFormed hw)
      rw [← length_renum (E := E)] at hs
      rw [redInst_of_wf hw]
      have hwt := wellFormed_target hs hw.2.2
      have hiff : MaxCut.MaxCutFeasible (toMaxCut (target (2 * (renum E).length) (renum E) K)) ↔
          MaxCut.MaxCutFeasible (n, E, K) := by
        rw [← target_feasible_iff hs, length_renum, ← feasible_renum (src_of_wellFormed hw)]
      rw [Bool.eq_iff_iff]
      simp only [simpleMaxCutDegreeThreeDec, hx, maxCutUnitDiskGraphsDec, bitDecode_bitEncode]
      simp only [decide_eq_true_eq]
      unfold MaxCutUnitDiskGraphsFeasible SimpleMaxCutDegreeThreeFeasible
      exact ⟨fun h => ⟨hwt, hiff.2 h.2⟩, fun h => ⟨hw, hiff.1 h.2⟩⟩
    · have hwf : wfB (n, E, K) = false := Bool.eq_false_iff.2 fun h => hw ((wfB_iff _).1 h)
      simp only [redInst, hwf, Bool.false_eq_true, ite_false, malformed_false]
      simp [simpleMaxCutDegreeThreeDec, hx, hw]

/-- **SAT reduces to MAX CUT on unit disk graphs.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Díaz and Kamiński (2007). -/
public theorem satDec_polyManyOneRed_maxCutUnitDiskGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maxCutUnitDiskGraphsDec :=
  Cslib.Complexity.PolyManyOneRed.trans satDec_polyManyOneRed_simpleMaxCutDegreeThree
    simpleMaxCutDegreeThree_polyManyOneRed_maxCutUnitDiskGraphs

end MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs
