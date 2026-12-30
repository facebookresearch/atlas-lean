/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# RECTANGULAR SPIRAL GALAXIES belongs to NP

Source:
E. D. Demaine, M. Löffler and C. Schmidt, "Rectangular Spiral Galaxies are still hard",
Computational Geometry 110 (2023), 101949, doi:10.1016/j.comgeo.2022.101949, Section 1
(Rectangular Galaxies) and Theorem 2.
-/
module

public import CSLibExt.Complexity.NPComplete.RectangularSpiralGalaxiesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSum
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# RECTANGULAR SPIRAL GALAXIES belongs to NP

A certificate gives the numbers `m` and `n` of rows and columns of cells, the lists `0, …, 2m` and
`0, …, 2n` of the rows and the columns of the doubled lattice, and entries: a centre `(a, b)` in
doubled coordinates with a rectangle of cells, rows `r₁ ≤ r ≤ r₂` and columns `c₁ ≤ c ≤ c₂`. The
check `check i w` asks that the lattice has `2m + 1` rows of `2n + 1` points with `m, n ≥ 1`; that
every rectangle is nonempty, lies on the board and is symmetric about its centre
(`r₁ + r₂ + 1 = a` and `c₁ + c₂ + 1 = b`), and that its centre is a marked point; that two entries
are equal or have disjoint rectangles; that every cell lies in some rectangle; and that every
marked point is the centre of some entry.

* `check_sound`: a passing certificate gives a well-formed instance and a solution of rectangular
  galaxies: a cell goes to the centre of the entry whose rectangle contains it. Two entries with
  the same centre are equal, as both rectangles contain the cell `((a - 1) / 2, (b - 1) / 2)`; by
  the symmetry, the cells around a centre lie in its rectangle; and a rectangle of cells induces a
  connected subgraph of the grid graph (`rect_connected`).
* `check_complete`, `length_certificate_le`: the galaxies of a solution give a passing certificate,
  one entry per centre with the galaxy's rectangle cut down to the board, of at most
  `40 (|x| + 1)³` bits on an encoding `x` of the instance.
* `checkRaw`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`, the points of the lattice through its
  `frameAt`; `checkRaw_eq` relates it to `check`. The sums `r₁ + r₂ + 1 = a` and the steps of the
  two lists go through the SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck`.
* `rectangularSpiralGalaxies_mem_NP`: RECTANGULAR SPIRAL GALAXIES belongs to NP.

`decodeNat_of_decode` is a copy of the private `decodeNat_eq_of_decode` of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, and `verifyWith`, `polyVerifyWith`
and the outline of the proof of `rectangularSpiralGalaxies_mem_NP` are adapted from its private
`verify` and `polyVerify` and from `conjunctiveBooleanQuery_mem_NP`, and `listRaw` from its private
`pairEqRaw`. `frames_of_decodeList` is adapted from the private `blocks_of_decode` of
`CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`, and `length_encode_pair` has the
proof of the private `length_encode_pair` of
`CSLibExt.Computability.Complexity.OracleNPCoNPSeparation`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectangularSpiralGalaxies

open SpiralGalaxies (rows cols centres IsSolution)

/-! ### Rectangles of cells are connected -/

/-- A rectangle of cells, rows `r₁ ≤ r ≤ r₂` and columns `c₁ ≤ c ≤ c₂`, induces a connected
subgraph of the grid graph. -/
private theorem rect_connected {m n r₁ r₂ c₁ c₂ : ℕ} (hr : r₁ ≤ r₂) (hm : r₂ < m) (hc : c₁ ≤ c₂)
    (hn : c₂ < n) :
    ((SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n).induce
      {p : Fin m × Fin n | r₁ ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) ≤ r₂ ∧ c₁ ≤ (p.2 : ℕ) ∧
        (p.2 : ℕ) ≤ c₂}).Connected := by
  set s := {p : Fin m × Fin n | r₁ ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) ≤ r₂ ∧ c₁ ≤ (p.2 : ℕ) ∧
    (p.2 : ℕ) ≤ c₂} with hs
  set G := (SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n).induce s
  -- a step along a column, then along a row, inside the rectangle
  have hrow : ∀ (y : Fin n) (hy : c₁ ≤ (y : ℕ) ∧ (y : ℕ) ≤ c₂) (k : ℕ) (hk : r₁ + k ≤ r₂),
      G.Reachable ⟨(⟨r₁, by omega⟩, y), ⟨le_rfl, hr, hy.1, hy.2⟩⟩
        ⟨(⟨r₁ + k, by omega⟩, y), ⟨by simp, hk, hy.1, hy.2⟩⟩ := by
    intro y hy k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      rw [SimpleGraph.induce_adj, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
      left
      exact ⟨Or.inl (by simp; omega), rfl⟩
  have hcol : ∀ (x : Fin m) (hx : r₁ ≤ (x : ℕ) ∧ (x : ℕ) ≤ r₂) (k : ℕ) (hk : c₁ + k ≤ c₂),
      G.Reachable ⟨(x, ⟨c₁, by omega⟩), ⟨hx.1, hx.2, le_rfl, hc⟩⟩
        ⟨(x, ⟨c₁ + k, by omega⟩), ⟨hx.1, hx.2, by simp, hk⟩⟩ := by
    intro x hx k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      rw [SimpleGraph.induce_adj, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
      right
      exact ⟨Or.inl (by simp; omega), rfl⟩
  -- every cell of the rectangle is reachable from its corner
  have hcorner : ∀ u : s, G.Reachable ⟨(⟨r₁, by omega⟩, ⟨c₁, by omega⟩),
      ⟨le_rfl, hr, le_rfl, hc⟩⟩ u := by
    rintro ⟨⟨x, y⟩, hx₁, hx₂, hy₁, hy₂⟩
    dsimp only at hx₁ hx₂ hy₁ hy₂
    have h₁ := hrow ⟨c₁, by omega⟩ ⟨le_rfl, hc⟩ ((x : ℕ) - r₁) (by omega)
    have h₂ := hcol x ⟨hx₁, hx₂⟩ ((y : ℕ) - c₁) (by omega)
    have e₁ : (⟨r₁ + ((x : ℕ) - r₁), by omega⟩ : Fin m) = x := Fin.ext (by simp; omega)
    have e₂ : (⟨c₁ + ((y : ℕ) - c₁), by omega⟩ : Fin n) = y := Fin.ext (by simp; omega)
    simp only [e₁] at h₁
    simp only [e₂] at h₂
    exact h₁.trans h₂
  have : Nonempty s := ⟨⟨(⟨r₁, by omega⟩, ⟨c₁, by omega⟩), ⟨le_rfl, hr, le_rfl, hc⟩⟩⟩
  exact SimpleGraph.Connected.mk fun u v => (hcorner u).symm.trans (hcorner v)

/-! ### The check on decoded instances -/

/-- An entry of the certificate: a centre `(a, b)` in doubled coordinates and the rectangle of
cells with rows `r₁ ≤ r ≤ r₂` and columns `c₁ ≤ c ≤ c₂`, written `(a, b, r₁, r₂, c₁, c₂)`. -/
private abbrev Entry := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The certificate `(m, n, R, C, S)`: the numbers `m` and `n` of rows and columns of cells, the
lists `R = [0, …, 2m]` and `C = [0, …, 2n]` of the rows and columns of the doubled lattice, and
the entries `S`, one for each centre. -/
private abbrev Certificate := ℕ × ℕ × List ℕ × List ℕ × List Entry

-- An entry: its rectangle is nonempty, lies on a board of `m` by `n` cells and is symmetric about
-- the entry's centre, which is a marked point of `i`.
private def entryOk (m n : ℕ) (i : RectangularSpiralGalaxiesInstance) : Entry → Bool
  | (a, b, r₁, r₂, c₁, c₂) => !decide (r₂ < r₁) && decide (r₂ < m) && !decide (c₂ < c₁) &&
      decide (c₂ < n) && decide (r₁ + r₂ + 1 = a) && decide (c₁ + c₂ + 1 = b) &&
      (i.getD a []).getD b false

-- The rectangles of two entries share no cell.
private def apart : Entry → Entry → Bool
  | (_, _, r₁, r₂, c₁, c₂), (_, _, r₁', r₂', c₁', c₂') =>
    decide (r₂ < r₁') || decide (r₂' < r₁) || decide (c₂ < c₁') || decide (c₂' < c₁)

-- The rectangle of an entry contains the cell at the point `(a, b)` of the doubled lattice, for
-- odd `a` and `b`.
private def covers (a b : ℕ) : Entry → Bool
  | (_, _, r₁, r₂, c₁, c₂) => !decide (a < 2 * r₁ + 1) && !decide (2 * r₂ + 1 < a) &&
      !decide (b < 2 * c₁ + 1) && !decide (2 * c₂ + 1 < b)

-- The entry's centre is the point `(a, b)`.
private def centredAt (a b : ℕ) (e : Entry) : Bool := decide (e.1 = a) && decide (e.2.1 = b)

-- The point `(a, b)` of the doubled lattice: a cell (both coordinates odd) lies in some rectangle,
-- and a marked point is the centre of some entry.
private def pointOk (i : RectangularSpiralGalaxiesInstance) (S : List Entry) (a b : ℕ) : Bool :=
  (!(decide (a % 2 = 1) && decide (b % 2 = 1)) || S.any (covers a b)) &&
    (!(i.getD a []).getD b false || S.any (centredAt a b))

/-- The check of a certificate `(m, n, R, C, S)` against a decoded instance `i`: the lattice has
`2m + 1` rows of `2n + 1` points with `m, n ≥ 1`, `R` and `C` list its rows and its columns,
every entry is good, two different entries have disjoint rectangles, every cell lies in some
rectangle, and every marked point is the centre of some entry. -/
private def check (i : RectangularSpiralGalaxiesInstance) (w : Certificate) : Bool :=
  decide (i.length = 2 * w.1 + 1) && decide (0 < w.1) &&
    decide ((i.getD 0 []).length = 2 * w.2.1 + 1) && decide (0 < w.2.1) &&
    (i.all fun row => decide (row.length = 2 * w.2.1 + 1)) &&
    decide (w.2.2.1 = List.range (2 * w.1 + 1)) &&
    decide (w.2.2.2.1 = List.range (2 * w.2.1 + 1)) &&
    w.2.2.2.2.all (entryOk w.1 w.2.1 i) &&
    (w.2.2.2.2.all fun e => w.2.2.2.2.all fun e' => decide (e = e') || apart e e') &&
    w.2.2.1.all fun a => w.2.2.2.1.all fun b => pointOk i w.2.2.2.2 a b

-- A list starts at `0` and each entry is followed by its successor, the last one by `k`, exactly
-- when it is `0, 1, …, k - 1`, for `k ≥ 1`.
private theorem succChain_iff_range {k : ℕ} (hk : 0 < k) (L : List ℕ) :
    ((decide (L.length = (L.tail ++ [k]).length) &&
        (L.zip (L.tail ++ [k])).all fun q => decide (q.2 = q.1 + 1)) &&
      decide (L.headD 0 = 0)) = decide (L = List.range k) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨hlen, hzip⟩, h0⟩ := h
    have hne : 0 < L.length := by
      rcases L with _ | ⟨x, L⟩
      · simp at hlen
      · simp
    have hsucc : ∀ t (ht : t < L.length),
        (L.tail ++ [k])[t]'(by simp; omega) = L[t] + 1 := by
      intro t ht
      have hm : (L[t], (L.tail ++ [k])[t]'(by simp; omega)) ∈ L.zip (L.tail ++ [k]) := by
        rw [List.mem_iff_getElem]
        exact ⟨t, by simp; omega, by simp⟩
      exact hzip _ hm
    have hval : ∀ t (ht : t < L.length), L[t] = t := by
      intro t
      induction t with
      | zero =>
        intro ht
        rcases L with _ | ⟨x, L⟩
        · simp at ht
        · simpa using h0
      | succ t ih =>
        intro ht
        have h₁ := hsucc t (by omega)
        rw [List.getElem_append_left (by simp; omega), List.getElem_tail] at h₁
        rw [h₁, ih (by omega)]
    have hk : L.length = k := by
      have h₁ := hsucc (L.length - 1) (by omega)
      rw [List.getElem_append_right (by simp)] at h₁
      simp only [List.length_tail, Nat.sub_self, List.getElem_cons_zero] at h₁
      rw [hval _ (by omega)] at h₁
      omega
    apply List.ext_getElem (by simp [hk])
    intro t h₁ h₂
    simp [hval t h₁]
  · rintro rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨by simp; omega, fun q hq => ?_⟩, ?_⟩
    · rw [List.mem_iff_getElem] at hq
      obtain ⟨t, ht, rfl⟩ := hq
      simp only [List.length_zip, List.length_range, List.length_append, List.length_tail,
        List.length_cons, List.length_nil] at ht
      simp only [List.getElem_zip, List.getElem_range]
      by_cases ht' : t < k - 1
      · rw [List.getElem_append_left (by simpa using ht'), List.getElem_tail, List.getElem_range]
      · rw [List.getElem_append_right (by simp; omega)]
        simp
        omega
    · rcases k with _ | k
      · omega
      · simp [List.range_succ_eq_map]

private theorem mem_centres {i : RectangularSpiralGalaxiesInstance} {a b : ℕ} :
    (a, b) ∈ centres i ↔
      a < i.length ∧ b < (i.getD 0 []).length ∧ (i.getD a []).getD b false = true := by
  simp only [centres, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', ⟨hb', hm⟩, rfl, rfl⟩
    exact ⟨ha', hb', hm⟩
  · rintro ⟨ha, hb, hm⟩
    exact ⟨a, ha, b, ⟨hb, hm⟩, rfl, rfl⟩

private theorem nodup_centres (i : RectangularSpiralGalaxiesInstance) : (centres i).Nodup := by
  rw [centres, List.nodup_flatMap]
  refine ⟨fun a _ => (List.nodup_range.filter _).map fun b b' h => by simpa using h, ?_⟩
  refine List.Pairwise.imp (fun {a a'} (hne : a ≠ a') => ?_) List.nodup_range
  intro p hp hp'
  simp only [List.mem_map, List.mem_filter, List.mem_range] at hp hp'
  obtain ⟨b, -, rfl⟩ := hp
  obtain ⟨b', -, h⟩ := hp'
  exact hne (congrArg Prod.fst h).symm

private theorem length_centres_le (i : RectangularSpiralGalaxiesInstance) :
    (centres i).length ≤ i.length * (i.getD 0 []).length := by
  rw [centres, List.length_flatMap]
  have h := List.sum_le_length_nsmul ((List.range i.length).map fun a =>
    (((List.range (i.getD 0 []).length).filter fun b => (i.getD a []).getD b false).map
      fun b => (a, b)).length) (i.getD 0 []).length (by
    simp only [List.mem_map, List.mem_range]
    rintro _ ⟨a, -, rfl⟩
    simp only [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp))
  simpa using h

-- The cell `(r, c)` lies in the rectangle of the entry `e`.
private def inRect (e : Entry) (r c : ℕ) : Prop :=
  e.2.2.1 ≤ r ∧ r ≤ e.2.2.2.1 ∧ e.2.2.2.2.1 ≤ c ∧ c ≤ e.2.2.2.2.2

/-- **Soundness.** A passing certificate gives a well-formed instance and a solution of
rectangular galaxies: a cell goes to the centre of the entry whose rectangle contains it. -/
private theorem check_sound {i : RectangularSpiralGalaxiesInstance} {w : Certificate}
    (h : check i w = true) : WellFormed i ∧ RectangularSpiralGalaxiesFeasible i := by
  classical
  obtain ⟨M, N, R, C, S⟩ := w
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, hM⟩, h0⟩, hN⟩, hrow⟩, hR⟩, hC⟩, hent⟩, hpair⟩, hpt⟩ := h
  rw [hR, hC] at hpt
  have hrowsM : rows i = M := by rw [rows, hi]; omega
  have hcolsN : cols i = N := by rw [cols, h0]; omega
  have hw : WellFormed i :=
    ⟨by omega, by omega, by omega, by omega, fun row hr => by rw [hrow row hr, h0]⟩
  -- the entries
  have hE : ∀ e ∈ S, e.2.2.1 ≤ e.2.2.2.1 ∧ e.2.2.2.1 < M ∧ e.2.2.2.2.1 ≤ e.2.2.2.2.2 ∧
      e.2.2.2.2.2 < N ∧ e.2.2.1 + e.2.2.2.1 + 1 = e.1 ∧ e.2.2.2.2.1 + e.2.2.2.2.2 + 1 = e.2.1 ∧
      (e.1, e.2.1) ∈ centres i := by
    rintro ⟨a, b, r₁, r₂, c₁, c₂⟩ he
    have h₁ := hent _ he
    simp only [entryOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, not_lt] at h₁
    obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩ := h₁
    dsimp only
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, mem_centres.mpr ⟨by omega, by omega, h₇⟩⟩
  -- every cell lies in some rectangle
  have hcov : ∀ k l, k < M → l < N → ∃ e ∈ S, inRect e k l := by
    intro k l hk hl
    have h₁ := hpt (2 * k + 1) (List.mem_range.mpr (by omega)) (2 * l + 1)
      (List.mem_range.mpr (by omega))
    simp only [pointOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, List.any_eq_true] at h₁
    obtain ⟨h₁, -⟩ := h₁
    rcases h₁ with h₁ | ⟨⟨a, b, r₁, r₂, c₁, c₂⟩, he, hc⟩
    · omega
    · refine ⟨_, he, ?_⟩
      simp only [covers, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        not_lt] at hc
      simp only [inRect]
      omega
  -- every marked point is the centre of some entry
  have hlist : ∀ a b, (a, b) ∈ centres i → ∃ e ∈ S, e.1 = a ∧ e.2.1 = b := by
    intro a b hab
    obtain ⟨ha, hb, hm⟩ := mem_centres.mp hab
    have h₁ := hpt a (List.mem_range.mpr (by omega)) b (List.mem_range.mpr (by omega))
    simp only [pointOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', hm,
      List.any_eq_true] at h₁
    obtain ⟨-, h₁⟩ := h₁
    rcases h₁ with h₁ | ⟨e, he, hc⟩
    · exact absurd h₁ (by simp)
    · simp only [centredAt, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨e, he, hc⟩
  -- two entries whose rectangles share a cell are equal
  have huniq : ∀ e ∈ S, ∀ e' ∈ S, ∀ k l, inRect e k l → inRect e' k l → e = e' := by
    rintro e he e' he' k l hk hk'
    rcases hpair e he e' he' with h₁ | h₁
    · exact h₁
    · obtain ⟨a, b, r₁, r₂, c₁, c₂⟩ := e
      obtain ⟨a', b', r₁', r₂', c₁', c₂'⟩ := e'
      simp only [apart, Bool.or_eq_true, decide_eq_true_eq] at h₁
      simp only [inRect] at hk hk'
      omega
  -- two entries with the same centre are equal
  have hcentre : ∀ e ∈ S, ∀ e' ∈ S, e.1 = e'.1 → e.2.1 = e'.2.1 → e = e' := by
    intro e he e' he' ha hb
    have h₁ := hE e he
    have h₂ := hE e' he'
    refine huniq e he e' he' ((e.1 - 1) / 2) ((e.2.1 - 1) / 2) ?_ ?_ <;>
      simp only [inRect] <;> omega
  -- the galaxy of a cell
  have hcov' : ∀ p : Fin (rows i) × Fin (cols i), ∃ e ∈ S, inRect e p.1 p.2 := fun p =>
    hcov p.1 p.2 (by omega) (by omega)
  choose E hES hEin using hcov'
  have hEc : ∀ p, ((E p).1, (E p).2.1) ∈ centres i := fun p => (hE (E p) (hES p)).2.2.2.2.2.2
  let g : Fin (rows i) × Fin (cols i) → Fin (centres i).length := fun p =>
    ⟨(centres i).idxOf ((E p).1, (E p).2.1), List.idxOf_lt_length_of_mem (hEc p)⟩
  have hlist' : ∀ j : Fin (centres i).length, ∃ f ∈ S, f.1 = ((centres i).get j).1 ∧
      f.2.1 = ((centres i).get j).2 := fun j =>
    hlist _ _ (by simp)
  choose F hFS hFa hFb using hlist'
  have hkey : ∀ j p, g p = j ↔ inRect (F j) p.1 p.2 := by
    intro j p
    constructor
    · intro hg
      have h₁ : (centres i)[(centres i).idxOf ((E p).1, (E p).2.1)]'
          (List.idxOf_lt_length_of_mem (hEc p)) = ((E p).1, (E p).2.1) :=
        List.getElem_idxOf _
      have h₂ : (centres i).idxOf ((E p).1, (E p).2.1) = j := congrArg Fin.val hg
      have h₃ : (centres i).get j = ((E p).1, (E p).2.1) := by
        rw [← h₁]
        simp [h₂]
      have hEF := hcentre _ (hES p) _ (hFS j) (by rw [hFa, h₃]) (by rw [hFb, h₃])
      rw [← hEF]
      exact hEin p
    · intro hp
      have hEF := huniq _ (hES p) _ (hFS j) _ _ (hEin p) hp
      apply Fin.ext
      change (centres i).idxOf ((E p).1, (E p).2.1) = j
      rw [hEF, hFa, hFb]
      exact (nodup_centres i).idxOf_getElem j j.2
  refine ⟨hw, g, fun j => ⟨fun p h₁ h₂ h₃ h₄ => ?_, fun p hp => ?_, ?_⟩, fun j => ?_⟩
  · -- the cells around a centre
    obtain ⟨h₅, h₆, h₇, h₈, h₉, h₁₀, -⟩ := hE (F j) (hFS j)
    have ha := hFa j
    have hb := hFb j
    rw [hkey]
    simp only [inRect]
    omega
  · -- the reflection about the centre
    obtain ⟨h₅, h₆, h₇, h₈, h₉, h₁₀, -⟩ := hE (F j) (hFS j)
    have ha := hFa j
    have hb := hFb j
    have hp' := (hkey j p).mp hp
    simp only [inRect] at hp'
    refine ⟨(⟨((centres i).get j).1 - 1 - p.1, by omega⟩,
      ⟨((centres i).get j).2 - 1 - p.2, by omega⟩), (hkey j _).mpr ?_, by dsimp only; omega,
      by dsimp only; omega⟩
    simp only [inRect]
    omega
  · -- the galaxy is a rectangle, hence connected
    have h₅ := hE (F j) (hFS j)
    have hset : {p : Fin (rows i) × Fin (cols i) | g p = j} =
        {p | (F j).2.2.1 ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) ≤ (F j).2.2.2.1 ∧ (F j).2.2.2.2.1 ≤ (p.2 : ℕ) ∧
          (p.2 : ℕ) ≤ (F j).2.2.2.2.2} := Set.ext fun p => hkey j p
    rw [hset]
    exact rect_connected h₅.1 (by omega) h₅.2.2.1 (by omega)
  · -- the galaxy is the rectangle of its entry
    refine ⟨(F j).2.2.1, (F j).2.2.2.1 + 1, (F j).2.2.2.2.1, (F j).2.2.2.2.2 + 1, fun p => ?_⟩
    rw [hkey]
    simp only [inRect]
    omega

/-- **Completeness.** A well-formed instance with a solution of rectangular galaxies passes the
certificate that gives, for each centre, the rectangle of its galaxy, cut down to the board. -/
private theorem check_complete {i : RectangularSpiralGalaxiesInstance} (hw : WellFormed i)
    (hf : RectangularSpiralGalaxiesFeasible i) :
    ∃ w : Certificate, check i w = true ∧ w.2.2.2.2.length ≤ (centres i).length := by
  classical
  obtain ⟨hodd, h3, hodd0, h30, hrows⟩ := hw
  obtain ⟨g, hsol, hrect⟩ := hf
  choose r₁ r₂ c₁ c₂ hr using hrect
  have hi : i.length = 2 * rows i + 1 := by rw [rows]; omega
  have h0 : (i.getD 0 []).length = 2 * cols i + 1 := by rw [cols]; omega
  have hM : 0 < rows i := by rw [rows]; omega
  have hN : 0 < cols i := by rw [cols]; omega
  have hcj : ∀ j : Fin (centres i).length,
      (((centres i).get j).1, ((centres i).get j).2) ∈ centres i := fun j => by simp
  -- the galaxy of a centre contains a cell around the centre
  have hin : ∀ j : Fin (centres i).length,
      r₁ j < min (r₂ j) (rows i) ∧ c₁ j < min (c₂ j) (cols i) := by
    intro j
    obtain ⟨ha, hb, -⟩ := mem_centres.mp (hcj j)
    let t : Fin (rows i) × Fin (cols i) :=
      (⟨min (((centres i).get j).1 / 2) (rows i - 1), by omega⟩,
        ⟨min (((centres i).get j).2 / 2) (cols i - 1), by omega⟩)
    have ht := (hsol j).1 t (by dsimp only [t]; omega) (by dsimp only [t]; omega)
      (by dsimp only [t]; omega) (by dsimp only [t]; omega)
    have h₁ := (hr j t).mp ht
    dsimp only [t] at h₁
    omega
  -- the galaxy of a centre, as a rectangle on the board
  have hgal : ∀ j p, g p = j ↔ r₁ j ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) ≤ min (r₂ j) (rows i) - 1 ∧
      c₁ j ≤ (p.2 : ℕ) ∧ (p.2 : ℕ) ≤ min (c₂ j) (cols i) - 1 := fun j p => by
    rw [hr j p]
    have := p.1.2
    have := p.2.2
    have := hin j
    omega
  -- it is symmetric about the centre
  have hsym : ∀ j, r₁ j + (min (r₂ j) (rows i) - 1) + 1 = ((centres i).get j).1 ∧
      c₁ j + (min (c₂ j) (cols i) - 1) + 1 = ((centres i).get j).2 := by
    intro j
    obtain ⟨h₁, h₂⟩ := hin j
    let lo : Fin (rows i) × Fin (cols i) := (⟨r₁ j, by omega⟩, ⟨c₁ j, by omega⟩)
    let up : Fin (rows i) × Fin (cols i) :=
      (⟨min (r₂ j) (rows i) - 1, by omega⟩, ⟨min (c₂ j) (cols i) - 1, by omega⟩)
    obtain ⟨q, hq, hq₁, hq₂⟩ := (hsol j).2.1 lo ((hgal j lo).mpr (by dsimp only [lo]; omega))
    obtain ⟨q', hq', hq'₁, hq'₂⟩ :=
      (hsol j).2.1 up ((hgal j up).mpr (by dsimp only [up]; omega))
    have h₃ := (hgal j q).mp hq
    have h₄ := (hgal j q').mp hq'
    dsimp only [lo, up] at hq₁ hq₂ hq'₁ hq'₂
    omega
  let ent : Fin (centres i).length → Entry := fun j =>
    (((centres i).get j).1, ((centres i).get j).2, r₁ j, min (r₂ j) (rows i) - 1, c₁ j,
      min (c₂ j) (cols i) - 1)
  refine ⟨(rows i, cols i, List.range (2 * rows i + 1), List.range (2 * cols i + 1),
    (List.finRange (centres i).length).map ent), ?_, by simp⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, hM⟩, h0⟩, hN⟩, fun row hrow => by rw [hrows row hrow, h0]⟩,
    trivial⟩, trivial⟩, ?_⟩, ?_⟩, ?_⟩
  · -- the entries
    intro e he
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
    obtain ⟨h₁, h₂⟩ := hin j
    obtain ⟨h₃, h₄⟩ := hsym j
    obtain ⟨-, -, hm⟩ := mem_centres.mp (hcj j)
    simp only [ent, entryOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, not_lt, hm, and_true]
    omega
  · -- two different centres have disjoint galaxies
    intro e he e' he'
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
    obtain ⟨j', -, rfl⟩ := List.mem_map.mp he'
    by_cases hjj : j = j'
    · left
      rw [hjj]
    · right
      obtain ⟨h₁, h₂⟩ := hin j
      obtain ⟨h₃, h₄⟩ := hin j'
      simp only [ent, apart, Bool.or_eq_true, decide_eq_true_eq]
      by_contra hc
      simp only [not_or, not_lt] at hc
      let p : Fin (rows i) × Fin (cols i) :=
        (⟨max (r₁ j) (r₁ j'), by omega⟩, ⟨max (c₁ j) (c₁ j'), by omega⟩)
      have hp := (hgal j p).mpr (by dsimp only [p]; omega)
      have hp' := (hgal j' p).mpr (by dsimp only [p]; omega)
      exact hjj (hp.symm.trans hp')
  · -- the points of the lattice
    intro a ha b hb
    rw [List.mem_range] at ha hb
    simp only [pointOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, List.any_eq_true, List.mem_map,
      List.mem_finRange, true_and]
    constructor
    · by_cases hab : a % 2 = 1 ∧ b % 2 = 1
      · right
        let p : Fin (rows i) × Fin (cols i) := (⟨(a - 1) / 2, by omega⟩, ⟨(b - 1) / 2, by omega⟩)
        have hp := (hgal (g p) p).mp rfl
        have hpa : (p.1 : ℕ) = (a - 1) / 2 := rfl
        have hpb : (p.2 : ℕ) = (b - 1) / 2 := rfl
        refine ⟨ent (g p), ⟨g p, rfl⟩, ?_⟩
        simp only [ent, covers, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          not_lt]
        omega
      · left
        omega
    · by_cases hm : (i.getD a []).getD b false = true
      · right
        have hab : (a, b) ∈ centres i := mem_centres.mpr ⟨by omega, by omega, hm⟩
        let j : Fin (centres i).length :=
          ⟨(centres i).idxOf (a, b), List.idxOf_lt_length_of_mem hab⟩
        have hj : (centres i).get j = (a, b) := List.getElem_idxOf _
        refine ⟨ent j, ⟨j, rfl⟩, ?_⟩
        simp only [ent, centredAt, hj, decide_true, Bool.and_self]
      · left
        simpa using hm

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyPair)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open Cslib.Complexity.Karp.SSVerify (ssCheck)

/-! ### Copied and adapted helpers

Each helper of this section is copied or adapted from another module, as its comment says.
-/

-- Copy of the private `decodeNat_eq_of_decode` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem decodeNat_of_decode {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

-- Adapted from the private `blocks_of_decode` of
-- `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`, with `blocks_decode_sound`:
-- a raw list that decodes is the list of the frames of its entries.
private theorem frames_of_decodeList {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs : List (List Bool), x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

-- Adapted from the private `verify` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, with the instance type, the
-- certificate type and the raw check as arguments.
/-- **The verifier.** The instance and the certificate decode, and the raw check `R` passes. -/
private def verifyWith (α β : Type) [BitstringEncoding α] [BitstringEncoding β]
    (R : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := α) q.1).isSome && (bitDecode (α := β) q.2).isSome && R q.1 q.2

-- Adapted from the private `polyVerify` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, with the raw check as an argument.
private theorem polyVerifyWith {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {R : List Bool → List Bool → Bool} (hα : PolyDecodable α) (hβ : PolyDecodable β)
    (hR : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => R (X s) (W s)) : IsPolyTime (verifyWith α β R) := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have h := combine Bool.and (combine Bool.and (hα _ hX) (hβ _ hW)) (hR hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verifyWith]

-- The same proof as the private `length_encode_pair` of
-- `CSLibExt.Computability.Complexity.OracleNPCoNPSeparation`, which states it for words: the length
-- of the encoding of a pair.
private theorem length_encode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp only [List.length_append, length_delimit]

/-! ### Reading raw numbers -/

-- The raw number `2 p + 1`.
private def oddOf (p : List Bool) : List Bool := true :: normalizeNat p

private theorem decodeNat_oddOf (p : List Bool) : decodeNat (oddOf p) = 2 * decodeNat p + 1 := by
  rw [oddOf, normalizeNat_eq_encode_decode, ← Cslib.Complexity.Karp.Emit3.encodeNat_bit1,
    decode_encodeNat]

-- The raw number `p` is odd.
private def isOdd (p : List Bool) : Bool := (normalizeNat p).headD false

private theorem isOdd_eq (p : List Bool) : isOdd p = decide (decodeNat p % 2 = 1) := by
  rw [isOdd, normalizeNat_eq_encode_decode, Cslib.Complexity.Karp.SSVerify.headD_encodeNat]

-- `a + 1 = a'` for raw numbers, decided by the SUBSET-SUM verifier.
private def succRaw (a a' : List Bool) : Bool :=
  ssCheck (delimit (normalizeNat a') ++ (delimit (normalizeNat a) ++ delimit [true])) [true, true]

private theorem succRaw_eq (a a' : List Bool) :
    succRaw a a' = decide (decodeNat a' = decodeNat a + 1) := by
  have he : delimit (normalizeNat a') ++ (delimit (normalizeNat a) ++ delimit [true]) =
      Cslib.Complexity.Karp.encodeSS [decodeNat a, 1] (decodeNat a') := by
    simp only [Cslib.Complexity.Karp.encodeSS, normalizeNat_eq_encode_decode, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    rfl
  rw [succRaw, he, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    decide_eq_true_iff]
  simp [Cslib.Complexity.Karp.SSVerify.pick, eq_comm]

-- `r₁ + r₂ + 1 = a` for raw numbers, decided by the SUBSET-SUM verifier.
private def sum3Raw (r₁ r₂ a : List Bool) : Bool :=
  ssCheck (delimit (normalizeNat a) ++
    (delimit (normalizeNat r₁) ++ (delimit (normalizeNat r₂) ++ delimit [true]))) [true, true, true]

private theorem sum3Raw_eq (r₁ r₂ a : List Bool) :
    sum3Raw r₁ r₂ a = decide (decodeNat r₁ + decodeNat r₂ + 1 = decodeNat a) := by
  have he : delimit (normalizeNat a) ++
      (delimit (normalizeNat r₁) ++ (delimit (normalizeNat r₂) ++ delimit [true])) =
      Cslib.Complexity.Karp.encodeSS [decodeNat r₁, decodeNat r₂, 1] (decodeNat a) := by
    simp only [Cslib.Complexity.Karp.encodeSS, normalizeNat_eq_encode_decode, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    rfl
  rw [sum3Raw, he, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    decide_eq_true_iff]
  simp [Cslib.Complexity.Karp.SSVerify.pick, Nat.add_assoc]

/-! ### Reading the raw lattice -/

private theorem frameAt_frames_of_le (bs : List (List Bool)) {j : List Bool}
    (hj : bs.length ≤ decodeNat j) : frameAt j (bs.map delimit).flatten = [] := by
  simp [frameAt, undelimitBlocks_flatten_delimit, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none hj]

private theorem frameAt_of_decode_le {α : Type} [BitstringEncoding α] {x j : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) (hj : as.length ≤ decodeNat j) :
    frameAt j x = [] := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decodeList h
  exact frameAt_frames_of_le bs (by rw [hf.length_eq]; exact hj)

-- The point `(a, b)` of a raw lattice `x` is marked.
private def markedRaw (x a b : List Bool) : Bool := (frameAt b (frameAt a x)).headD false

private theorem markedRaw_eq {x : List Bool} {i : RectangularSpiralGalaxiesInstance}
    (hx : bitDecode x = some i) (a b : List Bool) :
    markedRaw x a b = (i.getD (decodeNat a) []).getD (decodeNat b) false := by
  by_cases ha : decodeNat a < i.length
  · have hr := frameAt_decode hx ha
    rw [List.getD_eq_getElem _ _ ha]
    by_cases hb : decodeNat b < i[decodeNat a].length
    · rw [markedRaw, bool_eq_of_decode (frameAt_decode hr hb), List.getD_eq_getElem _ _ hb]
      rfl
    · rw [markedRaw, frameAt_of_decode_le (α := Bool) hr (by omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
  · rw [markedRaw, frameAt_of_decode_le hx (by omega)]
    have : i[decodeNat a]? = none := List.getElem?_eq_none (by omega)
    simp [List.getD_eq_getElem?_getD, this]
    rfl

private theorem frameCountEq_firstFrame {x : List Bool} {i : RectangularSpiralGalaxiesInstance}
    (hx : bitDecode x = some i) (d : List Bool) :
    frameCountEq d (firstFrame x) = decide ((i.getD 0 []).length = decodeNat d) := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decodeList hx
  cases hf with
  | nil => rfl
  | @cons b r bs rs hb _ =>
    simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, List.getD_cons_zero]
    exact frameCountEq_decode hb d

/-! ### Reading raw certificates -/

-- The six fields of a raw entry
-- `delimit a ++ (delimit b ++ (delimit r₁ ++ (delimit r₂ ++ (delimit c₁ ++ c₂))))`, as notations
-- for compositions of `firstFrame` and `afterFrame`.
local notation "fa" e:max => firstFrame e
local notation "fb" e:max => firstFrame (afterFrame e)
local notation "fr₁" e:max => firstFrame (afterFrame (afterFrame e))
local notation "fr₂" e:max => firstFrame (afterFrame (afterFrame (afterFrame e)))
local notation "fc₁" e:max => firstFrame (afterFrame (afterFrame (afterFrame (afterFrame e))))
local notation "fc₂" e:max => afterFrame (afterFrame (afterFrame (afterFrame (afterFrame e))))

-- The first field of a raw tuple whose first component is a number.
private theorem natField {β : Type} [BitstringEncoding β] {e : List Bool} {a : ℕ} {t : β}
    (h : bitDecode e = some (a, t)) :
    decodeNat (firstFrame e) = a ∧ bitDecode (afterFrame e) = some t :=
  ⟨Option.some.inj (decode_pair_fields h).1, (decode_pair_fields h).2⟩

private theorem fields_of_decode {e : List Bool} {a b r₁ r₂ c₁ c₂ : ℕ}
    (h : bitDecode e = some (a, b, r₁, r₂, c₁, c₂)) :
    decodeNat (fa e) = a ∧ decodeNat (fb e) = b ∧ decodeNat (fr₁ e) = r₁ ∧
      decodeNat (fr₂ e) = r₂ ∧ decodeNat (fc₁ e) = c₁ ∧ decodeNat (fc₂ e) = c₂ := by
  obtain ⟨h₁, h⟩ := natField h
  obtain ⟨h₂, h⟩ := natField h
  obtain ⟨h₃, h⟩ := natField h
  obtain ⟨h₄, h⟩ := natField h
  obtain ⟨h₅, h₆⟩ := natField h
  exact ⟨h₁, h₂, h₃, h₄, h₅, Option.some.inj h₆⟩

-- The five fields of a raw certificate
-- `delimit m ++ (delimit n ++ (delimit R ++ (delimit C ++ S)))`, as notations.
local notation "wm" w:max => firstFrame w
local notation "wn" w:max => firstFrame (afterFrame w)
local notation "wR" w:max => firstFrame (afterFrame (afterFrame w))
local notation "wC" w:max => firstFrame (afterFrame (afterFrame (afterFrame w)))
local notation "wS" w:max => afterFrame (afterFrame (afterFrame (afterFrame w)))

/-! ### The check on raw bit strings -/

-- An entry `e`, read on `delimit m ++ (delimit n ++ x)`.
private def entryRaw (ctx e : List Bool) : Bool :=
  !decide (decodeNat (fr₂ e) < decodeNat (fr₁ e)) &&
    decide (decodeNat (fr₂ e) < decodeNat (firstFrame ctx)) &&
    !decide (decodeNat (fc₂ e) < decodeNat (fc₁ e)) &&
    decide (decodeNat (fc₂ e) < decodeNat (firstFrame (afterFrame ctx))) &&
    sum3Raw (fr₁ e) (fr₂ e) (fa e) && sum3Raw (fc₁ e) (fc₂ e) (fb e) &&
    markedRaw (afterFrame (afterFrame ctx)) (fa e) (fb e)

-- Two raw entries are equal or their rectangles are disjoint.
private def pairInner (e e' : List Bool) : Bool :=
  (decide (decodeNat (fa e) = decodeNat (fa e')) && decide (decodeNat (fb e) = decodeNat (fb e')) &&
      decide (decodeNat (fr₁ e) = decodeNat (fr₁ e')) &&
      decide (decodeNat (fr₂ e) = decodeNat (fr₂ e')) &&
      decide (decodeNat (fc₁ e) = decodeNat (fc₁ e')) &&
      decide (decodeNat (fc₂ e) = decodeNat (fc₂ e'))) ||
    (decide (decodeNat (fr₂ e) < decodeNat (fr₁ e')) ||
      decide (decodeNat (fr₂ e') < decodeNat (fr₁ e)) ||
      decide (decodeNat (fc₂ e) < decodeNat (fc₁ e')) ||
      decide (decodeNat (fc₂ e') < decodeNat (fc₁ e)))

-- The entry `e` and every raw entry of the list `c`.
private def pairOuter (c e : List Bool) : Bool := allF pairInner e c

-- The rectangle of a raw entry `e` contains the cell at the point read on `delimit a ++ b`.
private def coverRaw (c e : List Bool) : Bool :=
  !decide (decodeNat (firstFrame c) < decodeNat (oddOf (fr₁ e))) &&
    !decide (decodeNat (oddOf (fr₂ e)) < decodeNat (firstFrame c)) &&
    !decide (decodeNat (afterFrame c) < decodeNat (oddOf (fc₁ e))) &&
    !decide (decodeNat (oddOf (fc₂ e)) < decodeNat (afterFrame c))

-- The raw entry `e` is centred at the point read on `delimit a ++ b`. Adapted from the private
-- `pairEqRaw` of `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private def listRaw (c e : List Bool) : Bool :=
  decide (decodeNat (fa e) = decodeNat (firstFrame c)) &&
    decide (decodeNat (fb e) = decodeNat (afterFrame c))

-- The point `(a, b)`, read on `delimit a ++ (delimit S ++ x)` and `b`.
private def pointCell (c b : List Bool) : Bool :=
  (!(isOdd (firstFrame c) && isOdd b) ||
      anyF coverRaw (delimit (firstFrame c) ++ b) (firstFrame (afterFrame c))) &&
    (!markedRaw (afterFrame (afterFrame c)) (firstFrame c) b ||
      anyF listRaw (delimit (firstFrame c) ++ b) (firstFrame (afterFrame c)))

-- The points of the row `a` of the lattice, read on `delimit C ++ (delimit S ++ x)` and `a`.
private def pointRow (c a : List Bool) : Bool :=
  allF pointCell (delimit a ++ afterFrame c) (firstFrame c)

-- A raw row of the lattice has `2 n + 1` points, for the raw number `n`.
private def rowLenRaw (n row : List Bool) : Bool := frameCountEq (oddOf n) row

-- The raw list `L` is `0, 1, …, 2 k`.
private def rangeRaw (k L : List Bool) : Bool :=
  all2 (fun _ a a' => succRaw a a') [] L (afterFrame L ++ delimit (oddOf k)) &&
    decide (decodeNat (firstFrame L) = decodeNat [])

/-- The check on a raw lattice `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  frameCountEq (oddOf (wm w)) x && decide (decodeNat [] < decodeNat (wm w)) &&
    frameCountEq (oddOf (wn w)) (firstFrame x) && decide (decodeNat [] < decodeNat (wn w)) &&
    allF rowLenRaw (wn w) x && rangeRaw (wm w) (wR w) && rangeRaw (wn w) (wC w) &&
    allF entryRaw (delimit (wm w) ++ (delimit (wn w) ++ x)) (wS w) &&
    allF pairOuter (wS w) (wS w) &&
    allF pointRow (delimit (wC w) ++ (delimit (wS w) ++ x)) (wR w)

/-! ### The raw check reads the decoded instance -/

private theorem entryRaw_eq {M N x e : List Bool} {m n : ℕ} {i : RectangularSpiralGalaxiesInstance}
    {ed : Entry} (hM : bitDecode (α := ℕ) M = some m) (hN : bitDecode (α := ℕ) N = some n)
    (hx : bitDecode x = some i) (he : bitDecode e = some ed) :
    entryRaw (delimit M ++ (delimit N ++ x)) e = entryOk m n i ed := by
  obtain ⟨a, b, r₁, r₂, c₁, c₂⟩ := ed
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := fields_of_decode he
  simp only [entryRaw, entryOk, firstFrame_delimit, afterFrame_delimit, sum3Raw_eq,
    markedRaw_eq hx, h₁, h₂, h₃, h₄, h₅, h₆, decodeNat_of_decode hM, decodeNat_of_decode hN]

private theorem pairInner_eq {e e' : List Bool} {ed ed' : Entry} (he : bitDecode e = some ed)
    (he' : bitDecode e' = some ed') : pairInner e e' = (decide (ed = ed') || apart ed ed') := by
  obtain ⟨a, b, r₁, r₂, c₁, c₂⟩ := ed
  obtain ⟨a', b', r₁', r₂', c₁', c₂'⟩ := ed'
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := fields_of_decode he
  obtain ⟨h₁', h₂', h₃', h₄', h₅', h₆'⟩ := fields_of_decode he'
  simp only [pairInner, apart, h₁, h₂, h₃, h₄, h₅, h₆, h₁', h₂', h₃', h₄', h₅', h₆',
    Prod.mk.injEq, Bool.decide_and, Bool.and_assoc]

private theorem coverRaw_eq {A B e : List Bool} {ed : Entry} (he : bitDecode e = some ed) :
    coverRaw (delimit A ++ B) e = covers (decodeNat A) (decodeNat B) ed := by
  obtain ⟨a, b, r₁, r₂, c₁, c₂⟩ := ed
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := fields_of_decode he
  simp only [coverRaw, covers, firstFrame_delimit, afterFrame_delimit, decodeNat_oddOf, h₃, h₄,
    h₅, h₆]

private theorem listRaw_eq {A B e : List Bool} {ed : Entry} (he : bitDecode e = some ed) :
    listRaw (delimit A ++ B) e = centredAt (decodeNat A) (decodeNat B) ed := by
  obtain ⟨a, b, r₁, r₂, c₁, c₂⟩ := ed
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := fields_of_decode he
  simp only [listRaw, centredAt, firstFrame_delimit, afterFrame_delimit, h₁, h₂]

private theorem pointCell_eq {A Sr x b : List Bool} {S : List Entry}
    {i : RectangularSpiralGalaxiesInstance} (hS : bitDecode Sr = some S)
    (hx : bitDecode x = some i) :
    pointCell (delimit A ++ (delimit Sr ++ x)) b = pointOk i S (decodeNat A) (decodeNat b) := by
  have h₁ : anyF coverRaw (delimit A ++ b) Sr = S.any (covers (decodeNat A) (decodeNat b)) :=
    anyF_decode hS fun _ _ he => coverRaw_eq he
  have h₂ : anyF listRaw (delimit A ++ b) Sr = S.any (centredAt (decodeNat A) (decodeNat b)) :=
    anyF_decode hS fun _ _ he => listRaw_eq he
  simp only [pointCell, pointOk, firstFrame_delimit, afterFrame_delimit, isOdd_eq, h₁, h₂,
    markedRaw_eq hx]

private theorem pointRow_eq {Cr Sr x A : List Bool} {C : List ℕ} {S : List Entry}
    {i : RectangularSpiralGalaxiesInstance} (hC : bitDecode Cr = some C)
    (hS : bitDecode Sr = some S) (hx : bitDecode x = some i) :
    pointRow (delimit Cr ++ (delimit Sr ++ x)) A = C.all fun b => pointOk i S (decodeNat A) b := by
  rw [pointRow, firstFrame_delimit, afterFrame_delimit]
  apply allF_decode hC
  intro b bd hb
  rw [pointCell_eq hS hx, decodeNat_of_decode hb]

private theorem decode_frames_nat (cs : List (List Bool)) :
    bitDecode (α := List ℕ) (cs.map delimit).flatten = some (cs.map decodeNat) := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat, undelimitBlocks_flatten_delimit]
  rfl

private theorem rangeRaw_eq {k Lr : List Bool} {L : List ℕ} (hL : bitDecode Lr = some L) :
    rangeRaw k Lr = decide (L = List.range (2 * decodeNat k + 1)) := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decodeList hL
  have hLbs : L = bs.map decodeNat := by
    clear hL
    induction hf with
    | nil => rfl
    | cons hb _ ih => simp [ih, decodeNat_of_decode hb]
  subst hLbs
  have hys : afterFrame (bs.map delimit).flatten ++ delimit (oddOf k) =
      ((bs.tail ++ [oddOf k]).map delimit).flatten := by
    cases bs with
    | nil => simp
    | cons b bs => simp [afterFrame_delimit]
  have hfirst : decodeNat (firstFrame (bs.map delimit).flatten) = (bs.map decodeNat).headD 0 := by
    cases bs with
    | nil => rfl
    | cons b bs => simp [firstFrame_delimit]
  have h0 : decodeNat [] = 0 := rfl
  rw [rangeRaw, hys, all2_decode (decode_frames_nat bs) (decode_frames_nat _)
    (Q := fun a a' => decide (a' = a + 1)) (fun _ _ a a' ha ha' => by
      rw [succRaw_eq, decodeNat_of_decode ha, decodeNat_of_decode ha']), hfirst, h0]
  rw [← succChain_iff_range (show 0 < 2 * decodeNat k + 1 by omega)]
  simp only [List.map_append, List.map_cons, List.map_nil, decodeNat_oddOf, List.map_tail]

private theorem checkRaw_eq {x w : List Bool} {i : RectangularSpiralGalaxiesInstance}
    {wd : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some wd) :
    checkRaw x w = check i wd := by
  obtain ⟨M, N, R, C, S⟩ := wd
  obtain ⟨hM, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hN, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hR, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨hC, hS⟩ := decode_pair_fields hw₃
  have hM' : bitDecode (α := ℕ) (wm w) = some M := hM
  have hN' : bitDecode (α := ℕ) (wn w) = some N := hN
  have hR' : bitDecode (α := List ℕ) (wR w) = some R := hR
  have hC' : bitDecode (α := List ℕ) (wC w) = some C := hC
  have hS' : bitDecode (α := List Entry) (wS w) = some S := hS
  have h₁ : allF rowLenRaw (wn w) x = i.all fun row => decide (row.length = 2 * N + 1) := by
    apply allF_decode hx
    intro b row hb
    rw [rowLenRaw, frameCountEq_decode hb, decodeNat_oddOf, decodeNat_of_decode hN']
  have h₂ : allF entryRaw (delimit (wm w) ++ (delimit (wn w) ++ x)) (wS w) =
      S.all (entryOk M N i) := by
    apply allF_decode hS'
    intro e ed he
    exact entryRaw_eq hM' hN' hx he
  have h₃ : allF pairOuter (wS w) (wS w) =
      S.all fun e => S.all fun e' => decide (e = e') || apart e e' := by
    apply allF_decode hS'
    intro e ed he
    rw [pairOuter]
    apply allF_decode hS'
    intro e' ed' he'
    exact pairInner_eq he he'
  have h₄ : allF pointRow (delimit (wC w) ++ (delimit (wS w) ++ x)) (wR w) =
      R.all fun a => C.all fun b => pointOk i S a b := by
    apply allF_decode hR'
    intro a ad ha
    rw [pointRow_eq hC' hS' hx, decodeNat_of_decode ha]
  have h0 : decodeNat [] = 0 := rfl
  simp only [checkRaw, check, frameCountEq_decode hx, frameCountEq_firstFrame hx, decodeNat_oddOf,
    decodeNat_of_decode hM', decodeNat_of_decode hN', h₁, h₂, h₃, h₄, rangeRaw_eq hR',
    rangeRaw_eq hC', h0]

/-! ### The verifier is polynomial-time -/

private theorem polyNorm {a : List Bool → List Bool} (ha : IsPolyTime a) :
    IsPolyTime fun s => normalizeNat (a s) :=
  ha.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat

private theorem polyOddOf {a : List Bool → List Bool} (ha : IsPolyTime a) :
    IsPolyTime fun s => oddOf (a s) :=
  polyAppend (polyConst [true]) (polyNorm ha)

private theorem polySSCheck {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => ssCheck (a s) (b s) :=
  (polyPair ha hb).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polySuccRaw {a a' : List Bool → List Bool} (ha : IsPolyTime a)
    (ha' : IsPolyTime a') : IsPolyTime fun s => succRaw (a s) (a' s) :=
  polySSCheck (polyPack (polyNorm ha') (polyPack (polyNorm ha) (polyConst (delimit [true]))))
    (polyConst [true, true])

private theorem polySum3Raw {r₁ r₂ a : List Bool → List Bool} (h₁ : IsPolyTime r₁)
    (h₂ : IsPolyTime r₂) (ha : IsPolyTime a) : IsPolyTime fun s => sum3Raw (r₁ s) (r₂ s) (a s) :=
  polySSCheck (polyPack (polyNorm ha) (polyPack (polyNorm h₁) (polyPack (polyNorm h₂)
    (polyConst (delimit [true]))))) (polyConst [true, true, true])

private theorem polyMarkedRaw {x a b : List Bool → List Bool} (hx : IsPolyTime x)
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime fun s => markedRaw (x s) (a s) (b s) :=
  polyHead (polyFrameAt hb (polyFrameAt ha hx))

private theorem polyIsOdd {a : List Bool → List Bool} (ha : IsPolyTime a) :
    IsPolyTime fun s => isOdd (a s) :=
  polyHead (polyNorm ha)

private theorem polyFields {e : List Bool → List Bool} (he : IsPolyTime e) :
    IsPolyTime (fun s => fa (e s)) ∧ IsPolyTime (fun s => fb (e s)) ∧
      IsPolyTime (fun s => fr₁ (e s)) ∧ IsPolyTime (fun s => fr₂ (e s)) ∧
      IsPolyTime (fun s => fc₁ (e s)) ∧ IsPolyTime (fun s => fc₂ (e s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact ⟨he.comp hF, (he.comp hA).comp hF, ((he.comp hA).comp hA).comp hF,
    (((he.comp hA).comp hA).comp hA).comp hF, ((((he.comp hA).comp hA).comp hA).comp hA).comp hF,
    ((((he.comp hA).comp hA).comp hA).comp hA).comp hA⟩

private theorem polyEntryRaw : IsPolyTime fun s => entryRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  obtain ⟨ha, hb, hr₁, hr₂, hc₁, hc₂⟩ := polyFields hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyNotB (polyNatLt hr₂ hr₁)) (polyNatLt hr₂ (hF.comp hF)))
    (polyNotB (polyNatLt hc₂ hc₁))) (polyNatLt hc₂ ((hF.comp hA).comp hF)))
    (polySum3Raw hr₁ hr₂ ha)) (polySum3Raw hc₁ hc₂ hb))
    (polyMarkedRaw ((hF.comp hA).comp hA) ha hb)

private theorem polyPairInner : IsPolyTime fun s => pairInner (firstFrame s) (afterFrame s) := by
  obtain ⟨ha, hb, hr₁, hr₂, hc₁, hc₂⟩ := polyFields polyFirstFrame
  obtain ⟨ha', hb', hr₁', hr₂', hc₁', hc₂'⟩ := polyFields polyAfterFrame
  exact combine Bool.or (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyNatEq ha ha') (polyNatEq hb hb')) (polyNatEq hr₁ hr₁'))
    (polyNatEq hr₂ hr₂')) (polyNatEq hc₁ hc₁')) (polyNatEq hc₂ hc₂'))
    (combine Bool.or (combine Bool.or (combine Bool.or (polyNatLt hr₂ hr₁') (polyNatLt hr₂' hr₁))
      (polyNatLt hc₂ hc₁')) (polyNatLt hc₂' hc₁))

private theorem polyPairOuter : IsPolyTime fun s => pairOuter (firstFrame s) (afterFrame s) :=
  polyAllF polyPairInner polyAfterFrame polyFirstFrame

private theorem polyCoverRaw : IsPolyTime fun s => coverRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  obtain ⟨-, -, hr₁, hr₂, hc₁, hc₂⟩ := polyFields hA
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyNotB (polyNatLt (hF.comp hF) (polyOddOf hr₁)))
    (polyNotB (polyNatLt (polyOddOf hr₂) (hF.comp hF))))
    (polyNotB (polyNatLt (hF.comp hA) (polyOddOf hc₁))))
    (polyNotB (polyNatLt (polyOddOf hc₂) (hF.comp hA)))

private theorem polyListRaw : IsPolyTime fun s => listRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  obtain ⟨ha, hb, -, -, -, -⟩ := polyFields hA
  exact combine Bool.and (polyNatEq ha (hF.comp hF)) (polyNatEq hb (hF.comp hA))

private theorem polyPointCell : IsPolyTime fun s => pointCell (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hc_a := hF.comp hF
  have hc_S := (hF.comp hA).comp hF
  have hc_x := (hF.comp hA).comp hA
  exact combine Bool.and
    (combine Bool.or (polyNotB (combine Bool.and (polyIsOdd hc_a) (polyIsOdd hA)))
      (polyAnyF polyCoverRaw (polyPack hc_a hA) hc_S))
    (combine Bool.or (polyNotB (polyMarkedRaw hc_x hc_a hA))
      (polyAnyF polyListRaw (polyPack hc_a hA) hc_S))

private theorem polyPointRow : IsPolyTime fun s => pointRow (firstFrame s) (afterFrame s) :=
  polyAllF polyPointCell (polyPack polyAfterFrame (polyFirstFrame.comp polyAfterFrame))
    (polyFirstFrame.comp polyFirstFrame)

private theorem polyRangeRaw {k L : List Bool → List Bool} (hk : IsPolyTime k)
    (hL : IsPolyTime L) : IsPolyTime fun s => rangeRaw (k s) (L s) := by
  have hP : IsPolyTime fun s => (fun _ a a' => succRaw a a') (firstFrame s)
      (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polySuccRaw (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)
  exact combine Bool.and (polyAll2 hP (polyConst []) hL
    (polyAppend (hL.comp polyAfterFrame) ((polyOddOf hk).comp
      Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit)))
    (polyNatEq (hL.comp polyFirstFrame) (polyConst []))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hm : IsPolyTime fun s => wm (W s) := hW.comp hF
  have hn : IsPolyTime fun s => wn (W s) := (hW.comp hA).comp hF
  have hR : IsPolyTime fun s => wR (W s) := ((hW.comp hA).comp hA).comp hF
  have hC : IsPolyTime fun s => wC (W s) := (((hW.comp hA).comp hA).comp hA).comp hF
  have hS : IsPolyTime fun s => wS (W s) := (((hW.comp hA).comp hA).comp hA).comp hA
  have hRow : IsPolyTime fun s => rowLenRaw (firstFrame s) (afterFrame s) :=
    polyFrameCountEq (polyOddOf hF) hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameCountEq (polyOddOf hm) hX) (polyNatLt (polyConst []) hm))
    (polyFrameCountEq (polyOddOf hn) (hX.comp hF))) (polyNatLt (polyConst []) hn))
    (polyAllF hRow hn hX)) (polyRangeRaw hm hR))
    (polyRangeRaw hn hC)) (polyAllF polyEntryRaw (polyPack hm (polyPack hn hX)) hS))
    (polyAllF polyPairOuter hS hS)) (polyAllF polyPointRow (polyPack hC (polyPack hS hX)) hR)

/-! ### The certificate is short -/

private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) (E : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ E) : (bitEncode l).length ≤ l.length * (2 * E + 1) := by
  change (((l.map bitEncode).map delimit).flatten).length ≤ _
  simpa [List.length_flatten, length_delimit, Function.comp_def] using
    List.sum_le_length_nsmul (l.map fun a => 2 * (bitEncode a).length + 1) (2 * E + 1)
      (by simpa using fun a ha => by have := h a ha; omega)

private theorem length_encode_nat_le (k : ℕ) : (bitEncode k).length ≤ k := by
  rw [BinaryNatEncoding.length_bitEncode, ← BinaryNatEncoding.length_encodeNat]
  exact Cslib.Complexity.Karp.EmitSS.encodeNat_length_le k

/-- **The certificate is short.** A passing certificate with at most one entry per centre has at
most `40 (|x| + 1)³` bits on an encoding `x` of the instance. -/
private theorem length_certificate_le {x : List Bool} {i : RectangularSpiralGalaxiesInstance}
    {w : Certificate} (hx : bitDecode x = some i) (hc : check i w = true)
    (hS : w.2.2.2.2.length ≤ (centres i).length) :
    (bitEncode w).length ≤ 40 * (x.length + 1) ^ 3 := by
  obtain ⟨M, N, R, C, S⟩ := w
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, hM⟩, h0⟩, hN⟩, -⟩, hR⟩, hC⟩, hent⟩, -⟩, -⟩ := hc
  dsimp only at hS
  rw [hR, hC]
  have hil : i.length ≤ x.length := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hx
  have h0l : (i.getD 0 []).length ≤ x.length := by
    obtain ⟨bs, hbs, hf⟩ := frames_of_decodeList hx
    cases hf with
    | nil => simp
    | @cons b r bs rs hb _ =>
      have h₁ := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb
      have h₂ : x.length = 2 * b.length + 1 + ((bs.map delimit).flatten).length := by
        rw [hbs]
        simp [length_delimit]
      simp only [List.getD_cons_zero]
      omega
  have hcen := length_centres_le i
  have hE : ∀ e ∈ S, (bitEncode e).length ≤ 11 * x.length + 5 := by
    rintro ⟨a, b, r₁, r₂, c₁, c₂⟩ he
    have h₁ := hent _ he
    simp only [entryOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, not_lt] at h₁
    obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, -⟩ := h₁
    simp only [length_encode_pair]
    have := length_encode_nat_le a
    have := length_encode_nat_le b
    have := length_encode_nat_le r₁
    have := length_encode_nat_le r₂
    have := length_encode_nat_le c₁
    have := length_encode_nat_le c₂
    omega
  have hSl := length_encode_list_le S _ hE
  have hRl := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
    (List.range (2 * M + 1)) (2 * M + 1) (by simp) fun a ha => List.mem_range.mp ha
  have hCl := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
    (List.range (2 * N + 1)) (2 * N + 1) (by simp) fun a ha => List.mem_range.mp ha
  have hMl := length_encode_nat_le M
  have hNl := length_encode_nat_le N
  simp only [length_encode_pair]
  set n := x.length
  have hSS : S.length * (2 * (11 * n + 5) + 1) ≤ n * n * (22 * n + 11) :=
    Nat.mul_le_mul (hS.trans (hcen.trans (Nat.mul_le_mul hil h0l))) (by omega)
  have hR' : (2 * M + 1) * (2 * (2 * M + 1) + 1) ≤ n * (2 * n + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hC' : (2 * N + 1) * (2 * (2 * N + 1) + 1) ≤ n * (2 * n + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e₁ : n * (2 * n + 1) = 2 * (n * n) + n := by ring
  have e₂ : n * n * (22 * n + 11) = 22 * (n * n * n) + 11 * (n * n) := by ring
  have e₃ : (n + 1) ^ 3 = n * n * n + 3 * (n * n) + 3 * n + 1 := by ring
  omega

/-! ### RECTANGULAR SPIRAL GALAXIES belongs to NP -/

/-- **RECTANGULAR SPIRAL GALAXIES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem rectangularSpiralGalaxies_mem_NP :
    rectangularSpiralGalaxiesDec ∈ Cslib.Complexity.NP := by
  classical
  have hinst : PolyDecodable RectangularSpiralGalaxiesInstance :=
    polyDecodable_list (polyDecodable_list polyDecodable_bool)
  have hent : PolyDecodable Entry :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_list hent))))
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 3,
    verifyWith RectangularSpiralGalaxiesInstance Certificate checkRaw,
    polyVerifyWith hinst hcert polyCheckRaw, fun x => ?_⟩
  cases hx : bitDecode (α := RectangularSpiralGalaxiesInstance) x with
  | none => simp [rectangularSpiralGalaxiesDec, hx, verifyWith]
  | some i =>
    simp only [rectangularSpiralGalaxiesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hc, hlen⟩ := check_complete hw hf
      refine ⟨bitEncode w, ?_, ?_⟩
      · simpa using length_certificate_le hx hc hlen
      · simp [verifyWith, hx, bitDecode_bitEncode, checkRaw_eq hx (bitDecode_bitEncode w), hc]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verifyWith, hw] at hv
      | some wd =>
        have hr : checkRaw x w = true := by simpa [verifyWith, hx, hw] using hv
        rw [checkRaw_eq hx hw] at hr
        exact check_sound hr

end MetaMathlibExt.Complexity.NPComplete.RectangularSpiralGalaxies
