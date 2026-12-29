/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Combinatorics.InfiniteWord.GeneralizedThueMorseSequence
import Mathlib.Data.Fintype.Pigeonhole

/-!
# SAT reduces to INDEPENDENT SET on `K_1,4`-free graphs

This module proves `satDec_polyManyOneRed_independentSetK14Free`: SAT reduces to INDEPENDENT SET
on `K_1,4`-free graphs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetK14Free

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Logic.LegacyPL
open MonotoneThreeSat (MonotoneThreeSatInstance monotoneThreeSatDec MonotoneThreeSatFeasible)
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)

-- The reduction starts from MONOTONE 3-SAT, whose formulas have three literals per clause. A
-- formula with `m` clauses has `3 m` literal occurrences, numbered along the flattened clause
-- list. Variables are never used as vertex numbers, since they are written in binary: the
-- occurrence `r` owns a row of the graph, and an occurrence of a variable is joined to the row of
-- the first occurrence of that variable.
--
-- Layout of the graph, with `ring m = 6 m m`:
-- * below `ring m`, the row `r < 3 m` holds the column pairs `2 (r m + j)` ("true") and
--   `2 (r m + j) + 1` ("false") for `j < m`, arranged on one cycle of length `2 m`;
-- * `ring m + o` is the vertex of the occurrence `o`; the three occurrences of a clause form a
--   triangle;
-- * `ring m + 3 m` is isolated.
-- The vertex of an occurrence of the literal `(x, b)` in the clause `j` is joined to column `j`
-- of the row of the first occurrence of `x`: to its "false" vertex when `b` is true, and to its
-- "true" vertex otherwise.
--
-- The `3 m m` pairs, the `m` triangles and the isolated vertex are cliques that cover the graph,
-- so an independent set has at most `3 m m + m + 1` vertices. One of that size takes one vertex
-- of every pair, which the cycles force to be the same colour class along each row, one
-- occurrence vertex per clause, and the isolated vertex. Reading the colour of the row of the
-- first occurrence of each variable as its value then satisfies every clause, and conversely.
-- Every vertex sees its neighbours inside at most three cliques, so the graph is `K_1,4`-free.

/-! ### Tests over the positions of a list -/

-- Some element `a` of `xs`, at a position `o`, passes the test `t (a, o)`.
private def anyAt {α : Type} (xs : List α) (t : α × ℕ → Bool) : Bool :=
  !(xs.zipIdx.flatMap fun p => if t p then [0] else []).isEmpty

private theorem anyAt_iff {α : Type} (xs : List α) (t : α × ℕ → Bool) :
    anyAt xs t = true ↔ ∃ o a, xs[o]? = some a ∧ t (a, o) = true := by
  have hz : ∀ p, p ∈ xs.zipIdx ↔ xs[p.2]? = some p.1 := fun p => List.mem_zipIdx_iff_getElem?
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have he : (xs.zipIdx.flatMap fun p => if t p then [0] else []) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro p hp
      have : t p = false := by
        cases htp : t p
        · rfl
        · exact absurd htp (by simpa using hn p.2 p.1 ((hz p).mp hp))
      simp [this]
    simp [anyAt, he] at h
  · rintro ⟨o, a, ho, hta⟩
    have hne : (xs.zipIdx.flatMap fun p => if t p then [0] else []) ≠ [] := by
      rw [Ne, List.flatMap_eq_nil_iff]
      intro h
      simpa [hta] using h (a, o) ((hz (a, o)).mpr ho)
    simpa [anyAt, List.isEmpty_iff] using hne

private theorem anyAt_mem {α : Type} (xs : List α) (s : α → Bool) :
    anyAt xs (fun p => s p.1) = true ↔ ∃ a ∈ xs, s a = true := by
  rw [anyAt_iff]
  constructor
  · rintro ⟨o, a, ho, hs⟩
    exact ⟨a, List.mem_of_getElem? ho, hs⟩
  · rintro ⟨a, ha, hs⟩
    obtain ⟨o, ho⟩ := List.mem_iff_getElem?.mp ha
    exact ⟨o, a, ho, hs⟩

-- The literal at position `r` of `ls` is the first one with the variable `x`.
private def firstAt (ls : List (ℕ × Bool)) (r x : ℕ) : Bool :=
  anyAt ls (fun p => decide (p.2 = r) && decide (p.1.1 = x)) &&
    !anyAt ls (fun p => decide (p.2 < r) && decide (p.1.1 = x))

private theorem firstAt_iff (ls : List (ℕ × Bool)) (r x : ℕ) :
    firstAt ls r x = true ↔ r < ls.length ∧ ls.findIdx (fun l => decide (l.1 = x)) = r := by
  have h1 : anyAt ls (fun p => decide (p.2 = r) && decide (p.1.1 = x)) = true ↔
      ∃ h : r < ls.length, ls[r].1 = x := by
    rw [anyAt_iff]
    constructor
    · rintro ⟨o, a, ho, ht⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨rfl, hx⟩ := ht
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp ho
      exact ⟨hlt, hx⟩
    · rintro ⟨hlt, hx⟩
      exact ⟨r, ls[r], List.getElem?_eq_getElem hlt, by simp [hx]⟩
  have h2 : anyAt ls (fun p => decide (p.2 < r) && decide (p.1.1 = x)) = true ↔
      ∃ o, ∃ h : o < ls.length, o < r ∧ ls[o].1 = x := by
    rw [anyAt_iff]
    constructor
    · rintro ⟨o, a, ho, ht⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp ho
      exact ⟨o, hlt, ht⟩
    · rintro ⟨o, hlt, hor, hx⟩
      exact ⟨o, ls[o], List.getElem?_eq_getElem hlt, by simp [hor, hx]⟩
  simp only [firstAt, Bool.and_eq_true, Bool.not_eq_true', h1]
  rw [← Bool.not_eq_true, h2]
  constructor
  · rintro ⟨⟨hlt, hx⟩, hno⟩
    refine ⟨hlt, (List.findIdx_eq hlt).mpr ⟨by simp [hx], fun j hj => ?_⟩⟩
    by_contra hj'
    exact hno ⟨j, by omega, hj, by simpa using hj'⟩
  · rintro ⟨hlt, hf⟩
    have hx := List.findIdx_getElem (w := hf ▸ hlt)
    subst hf
    refine ⟨⟨hlt, by simpa using hx⟩, ?_⟩
    rintro ⟨o, hlt', hor, hx'⟩
    have hno := List.not_of_lt_findIdx hor
    simp only [decide_eq_false_iff_not] at hno
    exact hno hx'

/-! ### The graph -/

private def ring (m : ℕ) : ℕ := 6 * m * m

private def order (m : ℕ) : ℕ := ring m + 3 * m + 1

private def budget (m : ℕ) : ℕ := 3 * m * m + m + 1

-- Consecutive vertices `u < v` of the cycle of one row, the first and last included.
private def cycleAdj (m u v : ℕ) : Bool :=
  decide (u / (2 * m) = v / (2 * m)) &&
    (decide (v = u + 1) || decide (u % (2 * m) = 0) && decide (v % (2 * m) = 2 * m - 1))

-- The vertex of the occurrence `o` is joined to the cycle vertex `u` in its clause's column, on
-- the row of the first occurrence of its variable, of the colour opposite to its sign.
private def cross (ls : List (ℕ × Bool)) (m u o : ℕ) : Bool :=
  anyAt ls fun p => decide (p.2 = o) && decide (u / 2 % m = o / 3) &&
    (decide (u % 2 = 1) == p.1.2) && firstAt ls (u / 2 / m) p.1.1

-- The edge relation, on vertices `u < v`.
private def edge (m : ℕ) (ls : List (ℕ × Bool)) (u v : ℕ) : Bool :=
  decide (u < v) &&
    if v < ring m then cycleAdj m u v
    else if v < ring m + 3 * m then
      (if ring m ≤ u then decide ((u - ring m) / 3 = (v - ring m) / 3)
       else cross ls m u (v - ring m))
    else false

private def edges (i : MonotoneThreeSatInstance) : List (ℕ × ℕ) :=
  ((List.range (order i.2.length)) ×ˢ (List.range (order i.2.length))).filter
    fun e => edge i.2.length i.2.flatten e.1 e.2

-- A clause of MONOTONE 3-SAT: three literals, with variables below `n`, all of one sign.
private def okClause (n : ℕ) (c : CNFClause) : Bool :=
  decide (c.length = 3) && !anyAt c (fun p => !decide (p.1.1 < n)) &&
    (!anyAt c (fun p => !p.1.2) || !anyAt c (fun p => p.1.2))

private def wellFormedB (i : MonotoneThreeSatInstance) : Bool :=
  !anyAt i.2 fun p => !okClause i.1 p.1

private abbrev target (i : MonotoneThreeSatInstance) : TriangleFreeIndependentSetInstance :=
  (order i.2.length, edges i, budget i.2.length)

-- Malformed formulas go to the malformed instance with bound `0`.
private def toInstance (i : MonotoneThreeSatInstance) : TriangleFreeIndependentSetInstance :=
  if wellFormedB i then target i else (0, [], 0)

private theorem wellFormedB_iff (i : MonotoneThreeSatInstance) :
    wellFormedB i = true ↔ MonotoneThreeSat.WellFormed i := by
  have hc (c : CNFClause) : okClause i.1 c = true ↔ c.length = 3 ∧ (∀ l ∈ c, l.1 < i.1) ∧
      ((∀ l ∈ c, l.2 = true) ∨ (∀ l ∈ c, l.2 = false)) := by
    have e1 : anyAt c (fun p => !decide (p.1.1 < i.1)) = false ↔ ∀ l ∈ c, l.1 < i.1 := by
      rw [← Bool.not_eq_true]
      exact (not_congr (anyAt_mem c (fun l => !decide (l.1 < i.1)))).trans (by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and, not_not])
    have e2 : anyAt c (fun p => !p.1.2) = false ↔ ∀ l ∈ c, l.2 = true := by
      rw [← Bool.not_eq_true]
      exact (not_congr (anyAt_mem c (fun l => !l.2))).trans (by simp)
    have e3 : anyAt c (fun p => p.1.2) = false ↔ ∀ l ∈ c, l.2 = false := by
      rw [← Bool.not_eq_true]
      exact (not_congr (anyAt_mem c (fun l => l.2))).trans (by simp)
    simp only [okClause, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      e1, e2, e3, and_assoc]
  unfold wellFormedB MonotoneThreeSat.WellFormed
  rw [Bool.not_eq_true', ← Bool.not_eq_true]
  refine (not_congr (anyAt_mem i.2 (fun c => !okClause i.1 c))).trans ?_
  simp only [Bool.not_eq_true', not_exists, not_and, Bool.not_eq_false]
  exact ⟨fun h c hc' => (hc c).mp (h c hc'), fun h c hc' => (hc c).mpr (h c hc')⟩

/-! ### Formulas with three literals per clause -/

private theorem getElem?_flatten {cs : List CNFClause} (h : ∀ c ∈ cs, c.length = 3) {k : ℕ}
    (hk : k < 3) (j : ℕ) : cs.flatten[3 * j + k]? = cs[j]?.bind (·[k]?) := by
  induction cs generalizing j with
  | nil => simp
  | cons c cs ih =>
    have hc : c.length = 3 := h c (by simp)
    cases j with
    | zero => simp [List.getElem?_append_left (show k < c.length by omega)]
    | succ j =>
      rw [List.flatten_cons, List.getElem?_append_right (show c.length ≤ 3 * (j + 1) + k by omega),
        hc, show 3 * (j + 1) + k - 3 = 3 * j + k by omega, ih (fun d hd => h d (by simp [hd]))]
      simp

/-! ### Rows, columns and colours -/

private theorem split_pair {m r j s : ℕ} (hj : j < m) (hs : s < 2) :
    (2 * (r * m + j) + s) / 2 / m = r ∧ (2 * (r * m + j) + s) / 2 % m = j ∧
      (2 * (r * m + j) + s) % 2 = s := by
  have hm : 0 < m := by omega
  have h2 : (2 * (r * m + j) + s) / 2 = j + r * m := by
    generalize r * m = A
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [h2, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hj, Nat.zero_add]
  · rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  · generalize r * m = A
    omega

private theorem cycleAdj_iff {m u v : ℕ} (hm : 0 < m) : cycleAdj m u v = true ↔
    u / 2 / m = v / 2 / m ∧
      (v = u + 1 ∨ u % 2 = 0 ∧ u / 2 % m = 0 ∧ v % 2 = 1 ∧ v / 2 % m = m - 1) := by
  have hu := Nat.mod_lt (u / 2) hm
  have hv := Nat.mod_lt (v / 2) hm
  simp only [cycleAdj, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.mod_mul,
    ← Nat.div_div_eq_div_mul]
  omega

-- The two cycle neighbours of a vertex of a row.
private def prevOnCycle (m u : ℕ) : ℕ :=
  if u / 2 % m = 0 ∧ u % 2 = 0 then u + (2 * m - 1) else u - 1

private def nextOnCycle (m u : ℕ) : ℕ :=
  if u / 2 % m = m - 1 ∧ u % 2 = 1 then u - (2 * m - 1) else u + 1

private theorem cycle_nbr {m u v : ℕ} (hm : 0 < m)
    (h : cycleAdj m u v = true ∨ cycleAdj m v u = true) :
    v = prevOnCycle m u ∨ v = nextOnCycle m u := by
  have eu : 2 * (u / 2 / m * m + u / 2 % m) + u % 2 = u := by
    rw [Nat.div_add_mod' (u / 2) m, Nat.div_add_mod]
  have ev : 2 * (v / 2 / m * m + v / 2 % m) + v % 2 = v := by
    rw [Nat.div_add_mod' (v / 2) m, Nat.div_add_mod]
  have hu := Nat.mod_lt (u / 2) hm
  have hv := Nat.mod_lt (v / 2) hm
  rw [cycleAdj_iff hm, cycleAdj_iff hm] at h
  unfold prevOnCycle nextOnCycle
  rcases h with ⟨hr, h⟩ | ⟨hr, h⟩
  · rw [hr] at eu
    generalize v / 2 / m * m = A at eu ev
    split_ifs <;> omega
  · rw [hr] at ev
    generalize u / 2 / m * m = A at eu ev
    split_ifs <;> omega

private theorem cycle_row_parity {m u v : ℕ} (hm : 0 < m) (h : cycleAdj m u v = true) :
    u / 2 / m = v / 2 / m ∧ u % 2 ≠ v % 2 := by
  obtain ⟨hr, h | h⟩ := (cycleAdj_iff hm).mp h
  · exact ⟨hr, by omega⟩
  · exact ⟨hr, by omega⟩

/-! ### The edge relation by vertex ranges -/

private theorem ring_eq (m : ℕ) : ring m = 2 * (3 * m * m) := by
  unfold ring
  ring

private theorem edge_low {m u v : ℕ} {ls : List (ℕ × Bool)} (hv : v < ring m) :
    edge m ls u v = (decide (u < v) && cycleAdj m u v) := by
  simp [edge, hv]

private theorem edge_occ {m u v : ℕ} {ls : List (ℕ × Bool)} (hu : ring m ≤ u) (hv : ring m ≤ v)
    (hv' : v < ring m + 3 * m) :
    edge m ls u v = (decide (u < v) && decide ((u - ring m) / 3 = (v - ring m) / 3)) := by
  simp [edge, hu, hv', Nat.not_lt.mpr hv]

private theorem edge_cross {m u v : ℕ} {ls : List (ℕ × Bool)} (hu : u < ring m)
    (hv : ring m ≤ v) (hv' : v < ring m + 3 * m) : edge m ls u v = cross ls m u (v - ring m) := by
  simp [edge, hv', Nat.not_lt.mpr hv, Nat.not_le.mpr hu, show u < v by omega]

private theorem edge_high {m u v : ℕ} {ls : List (ℕ × Bool)} (hv : ring m + 3 * m ≤ v) :
    edge m ls u v = false := by
  simp [edge, Nat.not_lt.mpr hv, show ¬ v < ring m by omega]

private theorem edge_lt {m u v : ℕ} {ls : List (ℕ × Bool)} (h : edge m ls u v = true) : u < v := by
  simp only [edge, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem sign_iff (u : ℕ) (b : Bool) :
    (decide (u % 2 = 1) == b) = true ↔ u % 2 = if b then 1 else 0 := by
  cases b <;> simp

private theorem cross_iff {ls : List (ℕ × Bool)} {m u o : ℕ} (hlen : ls.length = 3 * m)
    (ho : o < ls.length) : cross ls m u o = true ↔
      u = 2 * (ls.findIdx (fun l => decide (l.1 = ls[o].1)) * m + o / 3) +
        if ls[o].2 then 1 else 0 := by
  have hj : o / 3 < m := by omega
  set F := ls.findIdx (fun l => decide (l.1 = ls[o].1)) with hFdef
  have hF : F < ls.length :=
    List.findIdx_lt_length_of_exists ⟨ls[o], List.getElem_mem ho, by simp⟩
  have hs : (if ls[o].2 then 1 else 0) < 2 := by split <;> omega
  rw [cross, anyAt_iff]
  constructor
  · rintro ⟨o', a, ho', ht⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, sign_iff, firstAt_iff, and_assoc] at ht
    obtain ⟨hoo, hcol, hside, -, hfst⟩ := ht
    rw [hoo] at ho'
    obtain ⟨_, ha⟩ := List.getElem?_eq_some_iff.mp ho'
    rw [← ha] at hside hfst
    have eu : 2 * (u / 2 / m * m + u / 2 % m) + u % 2 = u := by
      rw [Nat.div_add_mod' (u / 2) m, Nat.div_add_mod]
    rw [← eu, hcol, hside, ← hfst]
  · intro hu
    obtain ⟨h1, h2, h3⟩ := split_pair (r := F) hj hs
    rw [← hu] at h1 h2 h3
    refine ⟨o, ls[o], List.getElem?_eq_getElem ho, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, sign_iff, firstAt_iff, and_assoc, true_and]
    exact ⟨h2, h3, h1 ▸ hF, h1.symm⟩

/-! ### Adjacency in the target graph -/

private theorem adj_iff (i : MonotoneThreeSatInstance) (a b : Fin (order i.2.length)) :
    (Graph (target i)).Adj a b ↔
      edge i.2.length i.2.flatten a b = true ∨ edge i.2.length i.2.flatten b a = true := by
  change (Cslib.Complexity.Karp.edgeGraph (order i.2.length) (edges i)).Adj a b ↔ _
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  simp only [edges, List.mem_filter, List.mem_product, List.mem_range, Fin.isLt, true_and]
  refine ⟨And.right, fun h => ⟨fun hab => ?_, h⟩⟩
  rw [hab] at h
  rcases h with h | h <;> exact lt_irrefl _ (edge_lt h)

section Adjacency

variable {i : MonotoneThreeSatInstance} {a b : Fin (order i.2.length)}

private theorem adj_low (hm : 0 < i.2.length) (ha : a.val < ring i.2.length)
    (hb : b.val < ring i.2.length) (h : (Graph (target i)).Adj a b) :
    b.val = prevOnCycle i.2.length a ∨ b.val = nextOnCycle i.2.length a := by
  rw [adj_iff, edge_low hb, edge_low ha] at h
  apply cycle_nbr hm
  simp only [Bool.and_eq_true] at h
  exact h.imp And.right And.right

private theorem adj_cross (ha : a.val < ring i.2.length) (hb : ring i.2.length ≤ b.val)
    (hb' : b.val < ring i.2.length + 3 * i.2.length) :
    (Graph (target i)).Adj a b ↔
      cross i.2.flatten i.2.length a (b.val - ring i.2.length) = true := by
  rw [adj_iff, edge_cross ha hb hb']
  have : edge i.2.length i.2.flatten b a = false := by
    cases h : edge i.2.length i.2.flatten b a
    · rfl
    · exact absurd (edge_lt h) (by omega)
  simp [this]

private theorem adj_occ (ha : ring i.2.length ≤ a.val) (hb : ring i.2.length ≤ b.val)
    (ha' : a.val < ring i.2.length + 3 * i.2.length)
    (hb' : b.val < ring i.2.length + 3 * i.2.length) :
    (Graph (target i)).Adj a b ↔
      a ≠ b ∧ (a.val - ring i.2.length) / 3 = (b.val - ring i.2.length) / 3 := by
  rw [adj_iff, edge_occ ha hb hb', edge_occ hb ha ha']
  simp only [Bool.and_eq_true, decide_eq_true_eq, ne_eq, Fin.ext_iff]
  omega

private theorem not_adj_high (ha : ring i.2.length + 3 * i.2.length ≤ a.val) :
    ¬ (Graph (target i)).Adj a b := by
  rw [adj_iff, edge_high ha]
  intro h
  have hb := b.isLt
  unfold order at hb
  simp only [Bool.false_eq_true, or_false] at h
  have := edge_lt h
  omega

-- The occurrence vertices joined to a vertex of a row lie in the clause of its column.
private theorem cross_column (hw : MonotoneThreeSat.WellFormed i) {u o : ℕ}
    (ho : o < 3 * i.2.length) (h : cross i.2.flatten i.2.length u o = true) :
    o / 3 = u / 2 % i.2.length := by
  have hlen : i.2.flatten.length = 3 * i.2.length :=
    (MetaMathlibExt.GeneralizedThueMorse.length_flatten_eq _ 3 fun c hc => (hw c hc).1).trans
    (Nat.mul_comm _ _)
  rw [cross_iff hlen (by omega)] at h
  have hs : (if i.2.flatten[o].2 then 1 else 0) < 2 := by split <;> omega
  rw [h, (split_pair (show o / 3 < i.2.length by omega) hs).2.1]

end Adjacency

/-! ### The target graph is `K_1,4`-free -/

private theorem k14_free {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i) :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 4)).IsIndContained (Graph (target i)) := by
  rintro ⟨e⟩
  have hctr : ∀ k : Fin 4, (Graph (target i)).Adj (e (Sum.inl 0)) (e (Sum.inr k)) :=
    fun k => e.map_adj_iff.mpr (by simp)
  have hleaf : ∀ k k' : Fin 4, ¬ (Graph (target i)).Adj (e (Sum.inr k)) (e (Sum.inr k')) :=
    fun k k' h => by simpa using e.map_adj_iff.mp h
  have hinj : ∀ k k' : Fin 4, (e (Sum.inr k)).val = (e (Sum.inr k')).val → k = k' :=
    fun k k' h => Sum.inr_injective (e.injective (Fin.ext h))
  set c := e (Sum.inl 0) with hc
  set R := ring i.2.length
  -- Two distinct leaves cannot share a class that forces them to be equal or adjacent.
  have pigeon (cls : Fin 4 → Fin 3)
      (hcls : ∀ k k', cls k = cls k' →
        (e (Sum.inr k)).val = (e (Sum.inr k')).val ∨
          (Graph (target i)).Adj (e (Sum.inr k)) (e (Sum.inr k')) ∨ k = k') : False := by
    obtain ⟨k, k', hne, hk⟩ := Fintype.exists_ne_map_eq_of_card_lt cls (by simp)
    rcases hcls k k' hk with h | h | h
    · exact hne (hinj k k' h)
    · exact hleaf k k' h
    · exact hne h
  by_cases hlow : c.val < R
  · -- a vertex of a row: its neighbours lie on its cycle or in the clause of its column
    have hm : 0 < i.2.length := by
      by_contra h0
      have h3 : 3 * i.2.length * i.2.length = 0 := by rw [Nat.eq_zero_of_not_pos h0]
      have := ring_eq i.2.length
      omega
    have occ (k : Fin 4) (hk : R ≤ (e (Sum.inr k)).val) :
        (e (Sum.inr k)).val < R + 3 * i.2.length ∧
          ((e (Sum.inr k)).val - R) / 3 = c.val / 2 % i.2.length := by
      by_cases hk' : (e (Sum.inr k)).val < R + 3 * i.2.length
      · exact ⟨hk', cross_column hw (by omega) ((adj_cross hlow hk hk').mp (hctr k))⟩
      · exact absurd (hctr k).symm (not_adj_high (by omega))
    refine pigeon (fun k => if R ≤ (e (Sum.inr k)).val then 0
      else if (e (Sum.inr k)).val = prevOnCycle i.2.length c then 1 else 2) fun k k' hk => ?_
    by_cases hkk : k = k'
    · exact .inr (.inr hkk)
    have hnbr (k : Fin 4) (hk : (e (Sum.inr k)).val < R) :=
      adj_low hm hlow hk (hctr k)
    by_cases h1 : R ≤ (e (Sum.inr k)).val <;> by_cases h2 : R ≤ (e (Sum.inr k')).val
    · obtain ⟨hb1, hc1⟩ := occ k h1
      obtain ⟨hb2, hc2⟩ := occ k' h2
      exact .inr (.inl ((adj_occ h1 h2 hb1 hb2).mpr
        ⟨fun h => hkk (hinj k k' (congrArg Fin.val h)), hc1.trans hc2.symm⟩))
    · simp only [h1, h2, ↓reduceIte] at hk
      split_ifs at hk <;> simp at hk
    · simp only [h1, h2, ↓reduceIte] at hk
      split_ifs at hk <;> simp at hk
    · simp only [h1, h2, ↓reduceIte] at hk
      by_cases p1 : (e (Sum.inr k)).val = prevOnCycle i.2.length c <;>
        by_cases p2 : (e (Sum.inr k')).val = prevOnCycle i.2.length c
      · exact .inl (p1.trans p2.symm)
      · simp [p1, p2] at hk
      · simp [p1, p2] at hk
      · exact .inl (((hnbr k (by omega)).resolve_left p1).trans
          ((hnbr k' (by omega)).resolve_left p2).symm)
  · by_cases hocc : c.val < R + 3 * i.2.length
    · -- an occurrence vertex: its neighbours lie in its clause, or are its one row vertex
      have hlen : i.2.flatten.length = 3 * i.2.length :=
        (MetaMathlibExt.GeneralizedThueMorse.length_flatten_eq _ 3 fun d hd => (hw d hd).1).trans
          (Nat.mul_comm _ _)
      have hR : R ≤ c.val := by omega
      refine pigeon (fun k => if R ≤ (e (Sum.inr k)).val then 0 else 1) fun k k' hk => ?_
      by_cases hkk : k = k'
      · exact .inr (.inr hkk)
      have lowv (k : Fin 4) (hk : (e (Sum.inr k)).val < R) := (cross_iff hlen (by omega)).mp
        ((adj_cross hk hR hocc).mp (hctr k).symm)
      have occv (k : Fin 4) (hk : R ≤ (e (Sum.inr k)).val) :
          (e (Sum.inr k)).val < R + 3 * i.2.length ∧
            ((e (Sum.inr k)).val - R) / 3 = (c.val - R) / 3 := by
        by_cases hk' : (e (Sum.inr k)).val < R + 3 * i.2.length
        · exact ⟨hk', ((adj_occ hk hR hk' hocc).mp (hctr k).symm).2⟩
        · exact absurd (hctr k).symm (not_adj_high (by omega))
      by_cases h1 : R ≤ (e (Sum.inr k)).val <;> by_cases h2 : R ≤ (e (Sum.inr k')).val
      · obtain ⟨hb1, hc1⟩ := occv k h1
        obtain ⟨hb2, hc2⟩ := occv k' h2
        exact .inr (.inl ((adj_occ h1 h2 hb1 hb2).mpr
          ⟨fun h => hkk (hinj k k' (congrArg Fin.val h)), hc1.trans hc2.symm⟩))
      · simp [h1, h2] at hk
      · simp [h1, h2] at hk
      · exact .inl ((lowv k (by omega)).trans (lowv k' (by omega)).symm)
    · exact not_adj_high (by omega) (hctr 0)

/-! ### Well-formedness of the target -/

private theorem target_wellFormed {i : MonotoneThreeSatInstance}
    (hw : MonotoneThreeSat.WellFormed i) : WellFormed (target i) := by
  refine ⟨⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩, k14_free hw, ?_, ?_⟩
  · rintro ⟨u, v⟩ h
    simp only [edges, List.mem_filter, List.mem_product, List.mem_range] at h
    refine ⟨h.1.1, h.1.2, (edge_lt h.2).ne, fun hr => ?_⟩
    simp only [edges, List.mem_filter, List.mem_product, List.mem_range] at hr
    exact absurd (edge_lt hr.2) (by have := edge_lt h.2; omega)
  · change 0 < budget i.2.length
    unfold budget
    omega
  · change budget i.2.length ≤ order i.2.length
    unfold budget order
    rw [ring_eq]
    omega

/-! ### Cliques covering the target graph -/

-- The clique containing `u`: its pair, its clause's triangle, or the isolated vertex.
private def part (m u : ℕ) : ℕ :=
  if u < ring m then u / 2 else if u < ring m + 3 * m then 3 * m * m + (u - ring m) / 3
  else 3 * m * m + m

private theorem part_lt {m u : ℕ} (hu : u < order m) : part m u < budget m := by
  have h := hu
  unfold part budget
  unfold order at h
  have := ring_eq m
  split_ifs <;> omega

private theorem edge_pair {m q : ℕ} (ls : List (ℕ × Bool)) (hm : 0 < m) (hq : q < 3 * m * m) :
    edge m ls (2 * q) (2 * q + 1) = true := by
  have hv : 2 * q + 1 < ring m := by rw [ring_eq]; omega
  rw [edge_low hv, Bool.and_eq_true, decide_eq_true_eq, cycleAdj_iff hm]
  refine ⟨by omega, ?_, .inl rfl⟩
  rw [show 2 * q / 2 = q by omega, show (2 * q + 1) / 2 = q by omega]

private theorem edge_step {m r j : ℕ} (ls : List (ℕ × Bool)) (hr : r < 3 * m) (hj : j + 1 < m) :
    edge m ls (2 * (r * m + j) + 1) (2 * (r * m + (j + 1)) + 0) = true := by
  have hm : 0 < m := by omega
  have := Nat.mul_le_mul_right m (show r + 1 ≤ 3 * m by omega)
  rw [Nat.add_one_mul] at this
  have hv : 2 * (r * m + (j + 1)) + 0 < ring m := by rw [ring_eq]; omega
  obtain ⟨a1, -, -⟩ := split_pair (r := r) (show j < m by omega) (show 1 < 2 by omega)
  obtain ⟨b1, -, -⟩ := split_pair (r := r) hj (show 0 < 2 by omega)
  rw [edge_low hv, Bool.and_eq_true, decide_eq_true_eq, cycleAdj_iff hm, a1, b1]
  exact ⟨by omega, rfl, .inl (by omega)⟩

private theorem edge_wrap {m r : ℕ} (ls : List (ℕ × Bool)) (hr : r < 3 * m) (hm : 0 < m) :
    edge m ls (2 * (r * m + 0) + 0) (2 * (r * m + (m - 1)) + 1) = true := by
  have := Nat.mul_le_mul_right m (show r + 1 ≤ 3 * m by omega)
  rw [Nat.add_one_mul] at this
  have hv : 2 * (r * m + (m - 1)) + 1 < ring m := by rw [ring_eq]; omega
  obtain ⟨a1, a2, a3⟩ := split_pair (r := r) hm (show 0 < 2 by omega)
  obtain ⟨b1, b2, b3⟩ := split_pair (r := r) (show m - 1 < m by omega) (show 1 < 2 by omega)
  rw [edge_low hv, Bool.and_eq_true, decide_eq_true_eq, cycleAdj_iff hm, a1, b1, a2, a3, b2, b3]
  refine ⟨by omega, rfl, ?_⟩
  by_cases h1 : m = 1
  · exact .inl (by subst h1; omega)
  · exact .inr ⟨rfl, rfl, rfl, rfl⟩

section Cover

variable {i : MonotoneThreeSatInstance}

private theorem part_adj {a b : Fin (order i.2.length)} (hne : a ≠ b)
    (h : part i.2.length a = part i.2.length b) : (Graph (target i)).Adj a b := by
  have hm3 := ring_eq i.2.length
  have ha := a.isLt
  have hb := b.isLt
  unfold order at ha hb
  have hne' : a.val ≠ b.val := fun h' => hne (Fin.ext h')
  unfold part at h
  by_cases h1 : (a : ℕ) < ring i.2.length <;> by_cases h2 : (b : ℕ) < ring i.2.length <;>
    simp only [h1, h2, ↓reduceIte] at h
  · have hm : 0 < i.2.length := by
      by_contra h0
      have h3 : 3 * i.2.length * i.2.length = 0 := by rw [Nat.eq_zero_of_not_pos h0]
      omega
    rw [adj_iff]
    rcases Nat.lt_or_gt_of_ne hne' with hl | hl
    · left
      rw [show (a : ℕ) = 2 * (a.val / 2) by omega, show (b : ℕ) = 2 * (a.val / 2) + 1 by omega]
      exact edge_pair _ hm (by omega)
    · right
      rw [show (b : ℕ) = 2 * (b.val / 2) by omega, show (a : ℕ) = 2 * (b.val / 2) + 1 by omega]
      exact edge_pair _ hm (by omega)
  · split_ifs at h <;> omega
  · split_ifs at h <;> omega
  · by_cases h3 : (a : ℕ) < ring i.2.length + 3 * i.2.length <;>
      by_cases h4 : (b : ℕ) < ring i.2.length + 3 * i.2.length <;>
      simp only [h3, h4, ↓reduceIte] at h
    · exact (adj_occ (by omega) (by omega) h3 h4).mpr ⟨hne, by omega⟩
    · omega
    · omega
    · omega

end Cover

/-! ### Satisfiable formulas give independent sets, and back -/

section Feasible

variable {i : MonotoneThreeSatInstance}

private theorem lit_eq (hw : MonotoneThreeSat.WellFormed i) {j k : ℕ} (hj : j < i.2.length)
    (hk : k < 3) : i.2.flatten[3 * j + k]? =
      some (i.2[j][k]'(by rw [(hw _ (List.getElem_mem hj)).1]; exact hk)) := by
  rw [getElem?_flatten (fun c hc => (hw c hc).1) hk j, List.getElem?_eq_getElem hj]
  exact List.getElem?_eq_getElem _

private theorem sat_of_feasible (hw : MonotoneThreeSat.WellFormed i)
    (h : TriangleFreeIndependentSetFeasible (target i)) : MonotoneThreeSatFeasible i := by
  classical
  obtain ⟨s, hcard, hind⟩ := h
  have hcard' : budget i.2.length ≤ s.card := hcard
  have hlen : i.2.flatten.length = 3 * i.2.length :=
    (MetaMathlibExt.GeneralizedThueMorse.length_flatten_eq _ 3 fun c hc => (hw c hc).1).trans
    (Nat.mul_comm _ _)
  have hR := ring_eq i.2.length
  -- `s` meets every clique of the cover
  have hinjOn : Set.InjOn (fun a : Fin (order i.2.length) => part i.2.length a) s := by
    intro a ha b hb hab
    by_contra hne
    exact hind ha hb hne (part_adj hne hab)
  have hsurj : ∀ t < budget i.2.length, ∃ a ∈ s, part i.2.length a = t := by
    have himg : s.image (fun a : Fin (order i.2.length) => part i.2.length a) =
        Finset.range (budget i.2.length) := by
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_range.mpr (part_lt a.isLt)
      · rw [Finset.card_range, Finset.card_image_of_injOn hinjOn]
        exact hcard'
    intro t ht
    have ht' : t ∈ s.image (fun a : Fin (order i.2.length) => part i.2.length a) :=
      himg ▸ Finset.mem_range.mpr ht
    simpa using Finset.mem_image.mp ht'
  let inS : ℕ → Prop := fun n => ∃ a ∈ s, (a : ℕ) = n
  have notBoth : ∀ u v, edge i.2.length i.2.flatten u v = true → inS u → inS v → False := by
    rintro u v he ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    have hne : a ≠ b := fun h' => by subst h'; exact lt_irrefl _ (edge_lt he)
    exact hind ha hb hne ((adj_iff i a b).mpr (.inl he))
  have pairHit : ∀ q < 3 * i.2.length * i.2.length, inS (2 * q) ∨ inS (2 * q + 1) := by
    intro q hq
    obtain ⟨a, ha, hpa⟩ := hsurj q (by unfold budget; omega)
    have ha' := a.isLt
    unfold part at hpa
    split_ifs at hpa with h1 h2
    · by_cases hpar : (a : ℕ) % 2 = 0
      · exact .inl ⟨a, ha, by omega⟩
      · exact .inr ⟨a, ha, by omega⟩
    · omega
    · omega
  -- along a row, the "false" vertices are all in `s` or all out of it
  have step : ∀ r < 3 * i.2.length, ∀ j, j + 1 < i.2.length →
      inS (2 * (r * i.2.length + j) + 1) → inS (2 * (r * i.2.length + (j + 1)) + 1) := by
    intro r hr j hj h
    have he := edge_step i.2.flatten hr hj
    have := Nat.mul_le_mul_right i.2.length (show r + 1 ≤ 3 * i.2.length by omega)
    rw [Nat.add_one_mul] at this
    refine (pairHit (r * i.2.length + (j + 1)) (by omega)).resolve_left fun h' => ?_
    exact notBoth _ _ he h (by simpa using h')
  have wrap : ∀ r < 3 * i.2.length,
      inS (2 * (r * i.2.length + (i.2.length - 1)) + 1) → inS (2 * (r * i.2.length) + 1) := by
    intro r hr h
    have hm : 0 < i.2.length := by omega
    have he := edge_wrap i.2.flatten hr hm
    have := Nat.mul_le_mul_right i.2.length (show r + 1 ≤ 3 * i.2.length by omega)
    rw [Nat.add_one_mul] at this
    refine (pairHit (r * i.2.length) (by omega)).resolve_left fun h' => ?_
    exact notBoth _ _ he (by simpa using h') h
  have fwd : ∀ r < 3 * i.2.length, ∀ j < i.2.length,
      inS (2 * (r * i.2.length) + 1) → inS (2 * (r * i.2.length + j) + 1) := by
    intro r hr j
    induction j with
    | zero => intro _ h; simpa using h
    | succ j ih => intro hj h; exact step r hr j hj (ih (by omega) h)
  have bwd : ∀ r < 3 * i.2.length, ∀ j < i.2.length,
      inS (2 * (r * i.2.length + j) + 1) → inS (2 * (r * i.2.length) + 1) := by
    intro r hr j hj h
    have up : ∀ d, j + d < i.2.length → inS (2 * (r * i.2.length + (j + d)) + 1) := by
      intro d
      induction d with
      | zero => intro _; simpa using h
      | succ d ih => intro hd; exact step r hr (j + d) (by omega) (ih (by omega))
    have hlast := up (i.2.length - 1 - j) (by omega)
    rw [show j + (i.2.length - 1 - j) = i.2.length - 1 by omega] at hlast
    exact wrap r hr hlast
  -- every clause has an occurrence vertex in `s`
  have clauseHit : ∀ j < i.2.length,
      ∃ o, o < 3 * i.2.length ∧ o / 3 = j ∧ inS (ring i.2.length + o) := by
    intro j hj
    obtain ⟨a, ha, hpa⟩ := hsurj (3 * i.2.length * i.2.length + j) (by unfold budget; omega)
    have ha' := a.isLt
    unfold part at hpa
    split_ifs at hpa with h1 h2
    · omega
    · exact ⟨a - ring i.2.length, by omega, by omega, a, ha, by omega⟩
    · omega
  -- read each variable off the row of its first occurrence
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → ℕ, ∀ x, F x = i.2.flatten.findIdx (fun l => decide (l.1 = x)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨val, hval⟩ : ∃ val : ℕ → Bool, ∀ x, val x = decide (¬ inS (2 * (F x * i.2.length) + 1)) :=
    ⟨_, fun _ => rfl⟩
  refine ⟨List.ofFn fun y : Fin i.1 => val y, List.length_ofFn, ?_⟩
  rw [CNF.satisfies_def]
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨o, ho, hoj, hin⟩ := clauseHit j hj
  have hlit := lit_eq hw hj (show o % 3 < 3 by omega)
  rw [show 3 * j + o % 3 = o by omega,
    List.getElem?_eq_getElem (show o < i.2.flatten.length by omega),
    Option.some.injEq] at hlit
  set l := i.2.flatten[o]'(by omega) with hl
  have hlm : l ∈ i.2[j] := by rw [hlit]; exact List.getElem_mem _
  have hF : F l.1 < 3 * i.2.length := by
    rw [hFdef]
    have := List.findIdx_lt_length_of_exists (p := fun l' => decide (l'.1 = l.1))
      ⟨l, List.getElem_mem _, by simp⟩
    omega
  have hrow := Nat.mul_le_mul_right i.2.length (show F l.1 + 1 ≤ 3 * i.2.length by omega)
  rw [Nat.add_one_mul] at hrow
  have hs : (if l.2 then 1 else 0) < 2 := by split <;> omega
  have hadj : edge i.2.length i.2.flatten (2 * (F l.1 * i.2.length + j) + if l.2 then 1 else 0)
      (ring i.2.length + o) = true := by
    rw [edge_cross (by omega) (by omega) (by omega), Nat.add_sub_cancel_left,
      cross_iff hlen (by omega), hoj, hFdef]
  have hnot : ¬ inS (2 * (F l.1 * i.2.length + j) + if l.2 then 1 else 0) := fun hu =>
    notBoth _ _ hadj hu hin
  rw [CNFClause.satisfies_def]
  refine ⟨l, hlm, ?_⟩
  have hx : l.1 < i.1 := (hw _ (List.getElem_mem hj)).2.1 l hlm
  rw [show (List.ofFn fun y : Fin i.1 => val y).getD l.1 false = val l.1 by
    simp [List.getD_eq_getElem?_getD, hx]]
  cases hb : l.2
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hnot
    have h1 : inS (2 * (F l.1 * i.2.length + j) + 1) := (pairHit _ (by omega)).resolve_left hnot
    rw [hval]
    simp [bwd (F l.1) hF j hj h1]
  · simp only [hb, ↓reduceIte] at hnot
    have h2 : ¬ inS (2 * (F l.1 * i.2.length) + 1) := fun h' => hnot (fwd (F l.1) hF j hj h')
    rw [hval]
    simp [h2]

end Feasible

section Feasible2

variable {i : MonotoneThreeSatInstance}

private theorem feasible_of_sat (hw : MonotoneThreeSat.WellFormed i)
    (h : MonotoneThreeSatFeasible i) : TriangleFreeIndependentSetFeasible (target i) := by
  classical
  obtain ⟨assign, -, hsat⟩ := h
  have hlen : i.2.flatten.length = 3 * i.2.length :=
    (MetaMathlibExt.GeneralizedThueMorse.length_flatten_eq _ 3 fun c hc => (hw c hc).1).trans
    (Nat.mul_comm _ _)
  have hR := ring_eq i.2.length
  obtain ⟨val, hval⟩ : ∃ val : ℕ → Bool, ∀ x, val x = assign.getD x false := ⟨_, fun _ => rfl⟩
  -- a satisfied literal in every clause, at the occurrence `3 j + pick j`
  have hpick : ∀ j : Fin i.2.length, ∃ k : Fin 3, ∃ hk : 3 * j.val + k.val < i.2.flatten.length,
      val (i.2.flatten[3 * j.val + k.val]'hk).1 = (i.2.flatten[3 * j.val + k.val]'hk).2 := by
    intro j
    obtain ⟨l, hl, hls⟩ := CNFClause.satisfies_def.mp
      ((CNF.satisfies_def.mp hsat) _ (List.getElem_mem j.isLt))
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hl
    have hk3 : k < 3 := by rwa [(hw _ (List.getElem_mem j.isLt)).1] at hk
    have hlit := lit_eq hw j.isLt hk3
    rw [List.getElem?_eq_getElem (show 3 * j.val + k < i.2.flatten.length by omega),
      Option.some.injEq] at hlit
    exact ⟨⟨k, hk3⟩, by omega, by rw [hval]; simpa [hlit] using hls⟩
  choose pick hpk hpick using hpick
  obtain ⟨side, hside⟩ : ∃ side : ℕ → ℕ, ∀ r,
      side r = if val (i.2.flatten.getD r (0, false)).1 then 0 else 1 := ⟨_, fun _ => rfl⟩
  let sel : ℕ → Prop := fun u =>
    (u < ring i.2.length ∧ u % 2 = side (u / 2 / i.2.length)) ∨
      (∃ j : Fin i.2.length, u = ring i.2.length + (3 * j.val + (pick j).val)) ∨
        u = ring i.2.length + 3 * i.2.length
  let S : Finset (Fin (order i.2.length)) := Finset.univ.filter fun a => sel a
  refine ⟨S, ?_, ?_⟩
  · -- one vertex for each clique of the cover
    change budget i.2.length ≤ S.card
    let g : ℕ → ℕ := fun t =>
      if t < 3 * i.2.length * i.2.length then 2 * t + side (t / i.2.length)
      else if h : t - 3 * i.2.length * i.2.length < i.2.length then
        ring i.2.length + (3 * (t - 3 * i.2.length * i.2.length) + (pick ⟨_, h⟩).val)
      else ring i.2.length + 3 * i.2.length
    have hside2 : ∀ r, side r < 2 := fun r => by rw [hside r]; split <;> omega
    have hg : ∀ t < budget i.2.length,
        g t < order i.2.length ∧ sel (g t) ∧ part i.2.length (g t) = t := by
      intro t ht
      unfold budget at ht
      by_cases h1 : t < 3 * i.2.length * i.2.length
      · have hs := hside2 (t / i.2.length)
        have hgt : g t = 2 * t + side (t / i.2.length) := by simp [g, h1]
        have hd : (2 * t + side (t / i.2.length)) / 2 = t := by omega
        refine ⟨by rw [hgt]; unfold order; omega, .inl ⟨by rw [hgt]; omega, ?_⟩, ?_⟩
        · rw [hgt, hd]
          omega
        · rw [hgt]
          unfold part
          split_ifs <;> omega
      · by_cases h2 : t - 3 * i.2.length * i.2.length < i.2.length
        · have hk := (pick ⟨_, h2⟩).isLt
          have hgt : g t =
              ring i.2.length + (3 * (t - 3 * i.2.length * i.2.length) + (pick ⟨_, h2⟩).val) := by
            simp [g, h1, h2]
          refine ⟨by rw [hgt]; unfold order; omega, .inr (.inl ⟨⟨_, h2⟩, hgt⟩), ?_⟩
          rw [hgt]
          unfold part
          split_ifs <;> omega
        · have hgt : g t = ring i.2.length + 3 * i.2.length := by simp [g, h1, h2]
          refine ⟨by rw [hgt]; unfold order; omega, .inr (.inr hgt), ?_⟩
          rw [hgt]
          unfold part
          split_ifs <;> omega
    have hsub : (Finset.range (budget i.2.length)).image g ⊆ S.map Fin.valEmbedding := by
      intro u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨h1, h2, -⟩ := hg t (Finset.mem_range.mp ht)
      exact Finset.mem_map.mpr ⟨⟨g t, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
    have hinj : Set.InjOn g (Finset.range (budget i.2.length)) := fun t ht t' ht' he => by
      rw [← (hg t (Finset.mem_range.mp ht)).2.2, ← (hg t' (Finset.mem_range.mp ht')).2.2, he]
    calc budget i.2.length = ((Finset.range (budget i.2.length)).image g).card := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      _ ≤ (S.map Fin.valEmbedding).card := Finset.card_le_card hsub
      _ = S.card := Finset.card_map _
  · -- no two selected vertices are joined
    have key : ∀ a b : Fin (order i.2.length), sel a → sel b → a ≠ b →
        (Graph (target i)).Adj a b → (a : ℕ) < ring i.2.length → False := by
      intro a b ha hb hne hab hlow
      have hm : 0 < i.2.length := by
        by_contra h0
        have h3 : 3 * i.2.length * i.2.length = 0 := by rw [Nat.eq_zero_of_not_pos h0]
        omega
      rcases ha with ⟨-, hsa⟩ | ⟨j, hj⟩ | hz
      · rcases hb with ⟨hbl, hsb⟩ | ⟨j, hj⟩ | hz
        · -- two row vertices: an edge joins two colours of one row
          rw [adj_iff, edge_low hbl, edge_low hlow] at hab
          simp only [Bool.and_eq_true] at hab
          rcases hab with ⟨-, hc⟩ | ⟨-, hc⟩
          · obtain ⟨hr, hp⟩ := cycle_row_parity hm hc
            exact hp (by rw [hsa, hsb, hr])
          · obtain ⟨hr, hp⟩ := cycle_row_parity hm hc
            exact hp (by rw [hsa, hsb, hr])
        · -- a row vertex and an occurrence vertex: the literal is satisfied
          have hk := (pick j).isLt
          have hjm := j.isLt
          have hbR : ring i.2.length ≤ (b : ℕ) := by omega
          have hbR' : (b : ℕ) < ring i.2.length + 3 * i.2.length := by omega
          have hc := (adj_cross hlow hbR hbR').mp hab
          rw [hj, Nat.add_sub_cancel_left, cross_iff hlen (hpk j)] at hc
          rw [show (3 * j.val + (pick j).val) / 3 = j.val by omega] at hc
          have hF := List.findIdx_lt_length_of_exists
            (p := fun l => decide (l.1 = (i.2.flatten[3 * j.val + (pick j).val]'(hpk j)).1))
            ⟨_, List.getElem_mem (hpk j), by simp⟩
          have hFx := List.findIdx_getElem (w := hF)
          simp only [decide_eq_true_eq] at hFx
          have hs : (if (i.2.flatten[3 * j.val + (pick j).val]'(hpk j)).2 then 1 else 0) < 2 := by
            split <;> omega
          obtain ⟨hr, -, hpar⟩ := split_pair (r := i.2.flatten.findIdx
            fun l => decide (l.1 = (i.2.flatten[3 * j.val + (pick j).val]'(hpk j)).1)) hjm hs
          rw [← hc] at hr hpar
          rw [hsa, hr, hside, List.getD_eq_getElem _ _ hF, hFx, hpick j] at hpar
          split at hpar <;> simp_all
        · exact not_adj_high (by omega) hab.symm
      · omega
      · omega
    intro a ha b hb hne hab
    have ha' : sel a := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' : sel b := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    by_cases hal : (a : ℕ) < ring i.2.length
    · exact key a b ha' hb' hne hab hal
    by_cases hbl : (b : ℕ) < ring i.2.length
    · exact key b a hb' ha' (Ne.symm hne) hab.symm hbl
    -- both vertices are occurrence vertices or the isolated vertex
    rcases ha' with ⟨h, -⟩ | ⟨j, hj⟩ | hz
    · exact hal h
    · rcases hb' with ⟨h, -⟩ | ⟨j', hj'⟩ | hz
      · exact hbl h
      · have hk := (pick j).isLt
        have hk' := (pick j').isLt
        have hjm := j.isLt
        have hjm' := j'.isLt
        have hsame := ((adj_occ (by omega) (by omega) (by omega) (by omega)).mp hab).2
        rw [hj, hj', Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hsame
        have hjj : j = j' := Fin.ext (by omega)
        subst hjj
        exact hne (Fin.ext (by rw [hj, hj']))
      · exact not_adj_high (by omega) hab.symm
    · exact not_adj_high (by omega) hab

end Feasible2

/-! ### The reduction is polynomial-time -/

private theorem polyRaw_anyAt {γ α : Type} [BitstringEncoding γ] [BitstringEncoding α]
    {xs : γ → List α} {t : γ → α × ℕ → Bool} (hxs : PolyRaw xs)
    (ht : PolyRaw fun q : γ × (α × ℕ) => t q.1 q.2) : PolyRaw fun c => anyAt (xs c) (t c) := by
  have hl := (PolyRaw.listFlatMapIdx (f := fun c p => if t c p then [0] else ([] : List ℕ)) hxs
    (PolyRaw.ite ht (PolyRaw.const [0]) (PolyRaw.const []))).comp PolyRaw.length
  refine (PolyRaw.ite ((PolyRaw.pair hl (PolyRaw.const 0)).comp PolyRaw.natEq)
    (PolyRaw.const false) (PolyRaw.const true)).congr fun c => ?_
  unfold anyAt
  cases h : ((xs c).zipIdx.flatMap fun p => if t c p then [0] else []) with
  | nil => simp
  | cons a l => simp

private theorem polyRaw_firstAt {γ : Type} [BitstringEncoding γ] {ls : γ → List (ℕ × Bool)}
    {r x : γ → ℕ} (hls : PolyRaw ls) (hr : PolyRaw r) (hx : PolyRaw x) :
    PolyRaw fun c => firstAt (ls c) (r c) (x c) := by
  have ho : PolyRaw fun q : γ × ((ℕ × Bool) × ℕ) => q.2.2 := PolyRaw.snd.comp PolyRaw.snd
  have hv : PolyRaw fun q : γ × ((ℕ × Bool) × ℕ) => q.2.1.1 :=
    PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst)
  have hr' : PolyRaw fun q : γ × ((ℕ × Bool) × ℕ) => r q.1 := PolyRaw.fst.comp hr
  have hx' := (PolyRaw.pair hv (PolyRaw.fst.comp hx)).comp PolyRaw.natEq
  have h1 := polyRaw_anyAt (t := fun c p => decide (p.2 = r c) && decide (p.1.1 = x c)) hls
    (PolyRaw.boolOp (· && ·) ((PolyRaw.pair ho hr').comp PolyRaw.natEq) hx')
  have h2 := polyRaw_anyAt (t := fun c p => decide (p.2 < r c) && decide (p.1.1 = x c)) hls
    (PolyRaw.boolOp (· && ·) ((PolyRaw.pair ho hr').comp PolyRaw.natLt) hx')
  exact (PolyRaw.boolOp (fun a b => a && !b) h1 h2).congr fun c => rfl

private theorem polyRaw_edge :
    PolyRaw fun c : ℕ × List (ℕ × Bool) × ℕ × ℕ => edge c.1 c.2.1 c.2.2.1 c.2.2.2 := by
  have hm : PolyRaw fun c : ℕ × List (ℕ × Bool) × ℕ × ℕ => c.1 := PolyRaw.fst
  have hls : PolyRaw fun c : ℕ × List (ℕ × Bool) × ℕ × ℕ => c.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have hu : PolyRaw fun c : ℕ × List (ℕ × Bool) × ℕ × ℕ => c.2.2.1 :=
    PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)
  have hv : PolyRaw fun c : ℕ × List (ℕ × Bool) × ℕ × ℕ => c.2.2.2 :=
    PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.snd)
  have hR : PolyRaw fun c : ℕ × List (ℕ × Bool) × ℕ × ℕ => ring c.1 :=
    (PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const 6) hm) hm).congr fun c => rfl
  have h2m := PolyRaw.natMul (PolyRaw.const 2) hm
  -- the cycle test
  have hcyc : PolyRaw fun c : ℕ × List (ℕ × Bool) × ℕ × ℕ => cycleAdj c.1 c.2.2.1 c.2.2.2 := by
    have e1 := (PolyRaw.pair (PolyRaw.natDiv hu h2m) (PolyRaw.natDiv hv h2m)).comp PolyRaw.natEq
    have e2 := (PolyRaw.pair hv (PolyRaw.natAdd hu (PolyRaw.const 1))).comp PolyRaw.natEq
    have e3 := (PolyRaw.pair ((PolyRaw.pair hu h2m).comp BinaryNatArith.natMod_raw)
      (PolyRaw.const 0)).comp PolyRaw.natEq
    have e4 := (PolyRaw.pair ((PolyRaw.pair hv h2m).comp BinaryNatArith.natMod_raw)
      (PolyRaw.natSub h2m (PolyRaw.const 1))).comp PolyRaw.natEq
    exact (PolyRaw.boolOp (· && ·) e1
      (PolyRaw.boolOp (· || ·) e2 (PolyRaw.boolOp (· && ·) e3 e4))).congr fun c => rfl
  -- the occurrence test, on `(c, (l, o'))` with the occurrence `o = v - ring m`
  have hcross : PolyRaw fun c : ℕ × List (ℕ × Bool) × ℕ × ℕ =>
      cross c.2.1 c.1 c.2.2.1 (c.2.2.2 - ring c.1) := by
    have hq1 {β : Type} [BitstringEncoding β] {f : ℕ × List (ℕ × Bool) × ℕ × ℕ → β}
        (hf : PolyRaw f) : PolyRaw fun q : (ℕ × List (ℕ × Bool) × ℕ × ℕ) × ((ℕ × Bool) × ℕ) =>
          f q.1 := PolyRaw.fst.comp hf
    have ho := hq1 (PolyRaw.natSub hv hR)
    have hpos : PolyRaw fun q : (ℕ × List (ℕ × Bool) × ℕ × ℕ) × ((ℕ × Bool) × ℕ) => q.2.2 :=
      PolyRaw.snd.comp PolyRaw.snd
    have hvar : PolyRaw fun q : (ℕ × List (ℕ × Bool) × ℕ × ℕ) × ((ℕ × Bool) × ℕ) => q.2.1.1 :=
      PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst)
    have hsgn : PolyRaw fun q : (ℕ × List (ℕ × Bool) × ℕ × ℕ) × ((ℕ × Bool) × ℕ) => q.2.1.2 :=
      PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.snd)
    have hhalf := PolyRaw.natDiv hu (PolyRaw.const 2)
    have t1 := (PolyRaw.pair hpos ho).comp PolyRaw.natEq
    have t2 := (PolyRaw.pair (hq1 ((PolyRaw.pair hhalf hm).comp BinaryNatArith.natMod_raw))
      (PolyRaw.natDiv ho (PolyRaw.const 3))).comp PolyRaw.natEq
    have t3 := PolyRaw.boolOp (· == ·) ((PolyRaw.pair
      (hq1 ((PolyRaw.pair hu (PolyRaw.const 2)).comp BinaryNatArith.natMod_raw))
      (PolyRaw.const 1)).comp PolyRaw.natEq) hsgn
    have t4 := polyRaw_firstAt (hq1 hls) (hq1 (PolyRaw.natDiv hhalf hm)) hvar
    exact (polyRaw_anyAt (xs := fun c : ℕ × List (ℕ × Bool) × ℕ × ℕ => c.2.1) hls
      (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) t1 t2) t3)
        t4)).congr fun c => rfl
  -- the triangle test
  have htri := (PolyRaw.pair (PolyRaw.natDiv (PolyRaw.natSub hu hR) (PolyRaw.const 3))
    (PolyRaw.natDiv (PolyRaw.natSub hv hR) (PolyRaw.const 3))).comp PolyRaw.natEq
  have hin := PolyRaw.ite ((PolyRaw.pair hu hR).comp PolyRaw.natLt) hcross htri
  have hmid := PolyRaw.ite ((PolyRaw.pair hv (PolyRaw.natAdd hR (PolyRaw.natMul
    (PolyRaw.const 3) hm))).comp PolyRaw.natLt) hin (PolyRaw.const false)
  have htop := PolyRaw.ite ((PolyRaw.pair hv hR).comp PolyRaw.natLt) hcyc hmid
  refine (PolyRaw.boolOp (· && ·) ((PolyRaw.pair hu hv).comp PolyRaw.natLt) htop).congr
    fun c => ?_
  simp only [edge, decide_eq_true_eq]
  by_cases h : c.2.2.1 < ring c.1
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_lt h]

private theorem filter_product_eq {α β : Type} (l₁ : List α) (l₂ : List β) (p : α × β → Bool) :
    (l₁ ×ˢ l₂).filter p =
      l₁.flatMap fun a => l₂.flatMap fun b => if p (a, b) then [(a, b)] else [] := by
  have hrow (a : α) : (l₂.map fun b => (a, b)).filter p =
      l₂.flatMap fun b => if p (a, b) then [(a, b)] else [] := by
    induction l₂ with
    | nil => rfl
    | cons b l ih => by_cases h : p (a, b) <;> simp [h, ih]
  induction l₁ with
  | nil => simp
  | cons a l ih => rw [List.product_cons, List.filter_append, ih, hrow, List.flatMap_cons]

private theorem order_le (i : MonotoneThreeSatInstance) {k : ℕ} (hk : (bitEncode i).length ≤ k) :
    order i.2.length ≤
      (Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + 1).eval k := by
  have h1 := PolyRaw.length_le_encode_list i.2
  have h2 : (bitEncode i.2).length ≤ (bitEncode i).length := by
    rw [PolyRaw.encode_prod i, List.length_append]
    omega
  have hm : i.2.length ≤ k := by omega
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  unfold order ring
  have := Nat.mul_le_mul hm hm
  nlinarith

private theorem polyRaw_toInstance : PolyRaw toInstance := by
  have hm : PolyRaw fun i : MonotoneThreeSatInstance => i.2.length :=
    PolyRaw.snd.comp PolyRaw.length
  have hN : PolyRaw fun i : MonotoneThreeSatInstance => order i.2.length :=
    (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const 6) hm) hm)
      (PolyRaw.natMul (PolyRaw.const 3) hm)) (PolyRaw.const 1)).congr fun i => rfl
  have hK : PolyRaw fun i : MonotoneThreeSatInstance => budget i.2.length :=
    (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const 3) hm) hm)
      hm) (PolyRaw.const 1)).congr fun i => rfl
  -- the edge list, as a flat map over pairs of vertices
  have hrange := PolyRaw.range hN _ fun i => order_le i le_rfl
  have hrange2 : PolyRaw fun p : MonotoneThreeSatInstance × ℕ => List.range (order p.1.2.length) :=
    PolyRaw.range (PolyRaw.fst.comp hN) _ fun p => order_le p.1 (by
      rw [PolyRaw.encode_prod p, List.length_append, length_delimit]
      omega)
  have hedge3 : PolyRaw fun q : (MonotoneThreeSatInstance × ℕ) × ℕ =>
      edge q.1.1.2.length q.1.1.2.flatten q.1.2 q.2 :=
    (PolyRaw.pair (PolyRaw.fst.comp (PolyRaw.fst.comp hm)) (PolyRaw.pair
      (PolyRaw.fst.comp (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.flatten)))
      (PolyRaw.pair (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd))).comp polyRaw_edge
  have hpairs := PolyRaw.listFlatMap (h := fun i : MonotoneThreeSatInstance =>
      List.range (order i.2.length))
    (f := fun i u => (List.range (order i.2.length)).flatMap fun v =>
      if edge i.2.length i.2.flatten u v then [(u, v)] else []) hrange
    (PolyRaw.listFlatMap (h := fun p : MonotoneThreeSatInstance × ℕ =>
        List.range (order p.1.2.length))
      (f := fun p v => if edge p.1.2.length p.1.2.flatten p.2 v then [(p.2, v)] else []) hrange2
      (PolyRaw.ite hedge3 (PolyRaw.singleton (PolyRaw.pair (PolyRaw.fst.comp PolyRaw.snd)
        PolyRaw.snd)) PolyRaw.nil))
  have hedges : PolyRaw edges := hpairs.congr fun i =>
    (filter_product_eq _ _ (fun e => edge i.2.length i.2.flatten e.1 e.2)).symm
  -- the well-formedness test
  have hok : PolyRaw fun q : MonotoneThreeSatInstance × (CNFClause × ℕ) =>
      !okClause q.1.1 q.2.1 := by
    have hn : PolyRaw fun q : MonotoneThreeSatInstance × (CNFClause × ℕ) => q.1.1 :=
      PolyRaw.fst.comp PolyRaw.fst
    have hc : PolyRaw fun q : MonotoneThreeSatInstance × (CNFClause × ℕ) => q.2.1 :=
      PolyRaw.snd.comp PolyRaw.fst
    have hsgn : PolyRaw fun q : (MonotoneThreeSatInstance × (CNFClause × ℕ)) × ((ℕ × Bool) × ℕ) =>
        q.2.1.2 := PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.snd)
    have hvar : PolyRaw fun q : (MonotoneThreeSatInstance × (CNFClause × ℕ)) × ((ℕ × Bool) × ℕ) =>
        decide (q.2.1.1 < q.1.1.1) :=
      (PolyRaw.pair (PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst)) (PolyRaw.fst.comp hn)).comp
        PolyRaw.natLt
    have a1 := polyRaw_anyAt (t := fun (q : MonotoneThreeSatInstance × (CNFClause × ℕ))
        (p : (ℕ × Bool) × ℕ) => !decide (p.1.1 < q.1.1)) hc
      (PolyRaw.boolOp (fun a _ => !a) hvar hvar)
    have a2 := polyRaw_anyAt (t := fun (_ : MonotoneThreeSatInstance × (CNFClause × ℕ))
        (p : (ℕ × Bool) × ℕ) => !p.1.2) hc (PolyRaw.boolOp (fun a _ => !a) hsgn hsgn)
    have a3 := polyRaw_anyAt (t := fun (_ : MonotoneThreeSatInstance × (CNFClause × ℕ))
        (p : (ℕ × Bool) × ℕ) => p.1.2) hc hsgn
    have hlen := (PolyRaw.pair (hc.comp PolyRaw.length) (PolyRaw.const 3)).comp PolyRaw.natEq
    exact (PolyRaw.boolOp (fun a b => !(a && b))
      (PolyRaw.boolOp (fun a b => a && !b) hlen a1)
      (PolyRaw.boolOp (fun a b => !a || !b) a2 a3)).congr fun q => rfl
  have hany := polyRaw_anyAt (xs := fun i : MonotoneThreeSatInstance => i.2)
    (t := fun (i : MonotoneThreeSatInstance) (p : CNFClause × ℕ) => !okClause i.1 p.1)
    PolyRaw.snd hok
  have hwf : PolyRaw wellFormedB := (PolyRaw.boolOp (fun a _ => !a) hany hany).congr fun i => rfl
  exact (PolyRaw.ite hwf (PolyRaw.pair hN (PolyRaw.pair hedges hK))
    (PolyRaw.const (0, [], 0))).congr fun i => rfl

/-! ### The reduction -/

private theorem toInstance_correct (i : MonotoneThreeSatInstance) :
    (MonotoneThreeSat.WellFormed i ∧ MonotoneThreeSatFeasible i) ↔
      (WellFormed (toInstance i) ∧ TriangleFreeIndependentSetFeasible (toInstance i)) := by
  by_cases hb : wellFormedB i = true
  · have hw := (wellFormedB_iff i).mp hb
    rw [show toInstance i = target i by simp [toInstance, hb]]
    exact ⟨fun h => ⟨target_wellFormed hw, feasible_of_sat hw h.2⟩,
      fun h => ⟨hw, sat_of_feasible hw h.2⟩⟩
  · rw [show toInstance i = (0, [], 0) by simp [toInstance, hb]]
    exact ⟨fun h => absurd ((wellFormedB_iff i).mpr h.1) hb,
      fun h => absurd h.1.2.2.1 (lt_irrefl 0)⟩

/-- **SAT reduces to INDEPENDENT SET on `K_1,4`-free graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT20], comment (cubic planar
graphs); Garey, Johnson and Stockmeyer (1976); ISGCI (`gc_388`). -/
public theorem satDec_polyManyOneRed_independentSetK14Free :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec independentSetK14FreeDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.1)
    ⟨fun x => bitEncode ((bitDecode (α := MonotoneThreeSatInstance) x).elim (0, [], 0) toInstance),
      (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
          (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
          (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
            FrameLoop.polyDecodable_bool))))
        polyRaw_toInstance (0, [], 0)).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := MonotoneThreeSatInstance) x with
  | none =>
    simp [monotoneThreeSatDec, independentSetK14FreeDec, hx, bitDecode_bitEncode, WellFormed]
  | some i =>
    simp only [monotoneThreeSatDec, independentSetK14FreeDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.mpr (toInstance_correct i)

end MetaMathlibExt.Complexity.NPComplete.IndependentSetK14Free
