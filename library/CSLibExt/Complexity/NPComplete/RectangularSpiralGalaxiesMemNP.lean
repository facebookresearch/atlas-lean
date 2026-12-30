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
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# RECTANGULAR SPIRAL GALAXIES belongs to NP

A certificate lists entries, each pairing a centre `(a, b)` in doubled coordinates with a
rectangle of cells, rows `r₁ ≤ r ≤ r₂` and columns `c₁ ≤ c ≤ c₂`. The check reads the board
size and enumerates the lattice points directly from the instance. The lattice must have `2m + 1`
rows of `2n + 1` points with `m, n ≥ 1`. Each rectangle must be nonempty, lie on the board and
be symmetric about its marked centre (`r₁ + r₂ + 1 = a` and `c₁ + c₂ + 1 = b`). Distinct entries
must have disjoint rectangles, every cell must lie in a rectangle and every marked point must
be the centre of an entry.

* `check_sound`: a passing certificate gives a well-formed instance and a solution of rectangular
  galaxies: a cell goes to the centre of the entry whose rectangle contains it. Two entries with
  the same centre are equal, as both rectangles contain the cell `((a - 1) / 2, (b - 1) / 2)`; by
  the symmetry, the cells around a centre lie in its rectangle; and a rectangle of cells induces a
  connected subgraph of the grid graph (`rect_connected`).
* `check_complete`, `length_certificate_le`: for a well-formed instance with a solution, take
  one entry per centre with the galaxy's rectangle cut down to the board. This certificate passes
  the check and has at most `N (22N + 11)` bits for a canonical instance encoding of `N` bits.
* `polyCheck`: the check on the decoded instance and certificate is polynomial-time on their
  canonical encodings. `mem_NP_of_polyRaw` handles decoding and the bound on arbitrary inputs.
* `rectangularSpiralGalaxies_mem_NP`: RECTANGULAR SPIRAL GALAXIES belongs to NP.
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

/-- The check accepts exactly when the lattice has odd dimensions at least three and uniform
row lengths, each entry gives a nonempty rectangle on the board symmetric about its marked
centre, distinct entries have disjoint rectangles, every cell is covered and every marked point
is the centre of an entry. -/
private def check (i : RectangularSpiralGalaxiesInstance) (S : List Entry) : Bool :=
  decide (i.length % 2 = 1) && decide (3 ≤ i.length) &&
    decide ((i.getD 0 []).length % 2 = 1) && decide (3 ≤ (i.getD 0 []).length) &&
    (i.all fun row => decide (row.length = (i.getD 0 []).length)) &&
    S.all (entryOk (rows i) (cols i) i) &&
    (S.all fun e => S.all fun e' => decide (e = e') || apart e e') &&
    (List.range i.length).all fun a => (List.range (i.getD 0 []).length).all fun b =>
      pointOk i S a b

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
private theorem check_sound {i : RectangularSpiralGalaxiesInstance} {S : List Entry}
    (h : check i S = true) : WellFormed i ∧ RectangularSpiralGalaxiesFeasible i := by
  classical
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hodd, h3⟩, hodd0⟩, h30⟩, hrow⟩, hent⟩, hpair⟩, hpt⟩ := h
  have hw : WellFormed i := ⟨hodd, h3, hodd0, h30, hrow⟩
  have hi : i.length = 2 * rows i + 1 := by rw [rows]; omega
  have h0 : (i.getD 0 []).length = 2 * cols i + 1 := by rw [cols]; omega
  -- the entries
  have hE : ∀ e ∈ S, e.2.2.1 ≤ e.2.2.2.1 ∧ e.2.2.2.1 < rows i ∧ e.2.2.2.2.1 ≤ e.2.2.2.2.2 ∧
      e.2.2.2.2.2 < cols i ∧ e.2.2.1 + e.2.2.2.1 + 1 = e.1 ∧ e.2.2.2.2.1 + e.2.2.2.2.2 + 1 = e.2.1 ∧
      (e.1, e.2.1) ∈ centres i := by
    rintro ⟨a, b, r₁, r₂, c₁, c₂⟩ he
    have h₁ := hent _ he
    simp only [entryOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, not_lt] at h₁
    obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩ := h₁
    dsimp only
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, mem_centres.mpr ⟨by omega, by omega, h₇⟩⟩
  -- every cell lies in some rectangle
  have hcov : ∀ k l, k < rows i → l < cols i → ∃ e ∈ S, inRect e k l := by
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
    have h₁ := hpt a (List.mem_range.mpr ha) b (List.mem_range.mpr hb)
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
    hcov p.1 p.2 p.1.2 p.2.2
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
    exact rect_connected h₅.1 h₅.2.1 h₅.2.2.1 h₅.2.2.2.1
  · -- the galaxy is the rectangle of its entry
    refine ⟨(F j).2.2.1, (F j).2.2.2.1 + 1, (F j).2.2.2.2.1, (F j).2.2.2.2.2 + 1, fun p => ?_⟩
    rw [hkey]
    simp only [inRect]
    omega

/-- **Completeness.** A well-formed instance with a solution of rectangular galaxies passes the
certificate that gives, for each centre, the rectangle of its galaxy, cut down to the board. -/
private theorem check_complete {i : RectangularSpiralGalaxiesInstance} (hw : WellFormed i)
    (hf : RectangularSpiralGalaxiesFeasible i) :
    ∃ S : List Entry, check i S = true ∧ S.length ≤ (centres i).length := by
  classical
  obtain ⟨hodd, h3, hodd0, h30, hrows⟩ := hw
  obtain ⟨g, hsol, hrect⟩ := hf
  choose r₁ r₂ c₁ c₂ hr using hrect
  have hi : i.length = 2 * rows i + 1 := by rw [rows]; omega
  have h0 : (i.getD 0 []).length = 2 * cols i + 1 := by rw [cols]; omega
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
  refine ⟨(List.finRange (centres i).length).map ent, ?_, by simp⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨hodd, h3⟩, hodd0⟩, h30⟩, hrows⟩, ?_⟩, ?_⟩, ?_⟩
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

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The verifier is polynomial-time -/

attribute [local fun_prop] PolyRaw.le BinaryNatGcd.mod2

private theorem polyCheck :
    PolyRaw (fun z : RectangularSpiralGalaxiesInstance × List Entry => check z.1 z.2) := by
  unfold check rows cols entryOk apart pointOk covers centredAt
  fun_prop

/-! ### The certificate is short -/

open Cslib.Complexity.PolyTimeKit in
/-- If the check passes and the list has at most as many entries as there are centres,
its encoding has at most `N (22N + 11)` bits, where `N` is the length of the canonical
encoding of the instance. -/
private theorem length_certificate_le {i : RectangularSpiralGalaxiesInstance} {S : List Entry}
    (hc : check i S = true) (hS : S.length ≤ (centres i).length) :
    (bitEncode S).length ≤ (bitEncode i).length * (22 * (bitEncode i).length + 11) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨-, h3⟩, -⟩, h30⟩, hrow⟩, hent⟩, -⟩, -⟩ := hc
  -- Each row contributes at least its width to the encoding.
  have hgrid : i.length * (i.getD 0 []).length ≤ (bitEncode i).length := by
    simpa [PolyRaw.encode_list, List.length_flatten, length_delimit, Function.comp_def] using
      List.length_nsmul_le_sum (i.map fun row => 2 * (bitEncode row).length + 1)
        (i.getD 0 []).length (by
          simp only [List.mem_map]
          rintro _ ⟨row, hr, rfl⟩
          rw [← hrow row hr]
          have := PolyRaw.length_le_encode_list row
          omega)
  have hil : i.length ≤ (bitEncode i).length :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans hgrid
  have h0l : (i.getD 0 []).length ≤ (bitEncode i).length :=
    (Nat.le_mul_of_pos_left _ (by omega)).trans hgrid
  have hE : ∀ e ∈ S, (bitEncode e).length ≤ 11 * (bitEncode i).length + 5 := by
    rintro ⟨a, b, r₁, r₂, c₁, c₂⟩ he
    have h := hent _ he
    simp only [entryOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, not_lt] at h
    unfold rows cols at h
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have := size_le_self a
    have := size_le_self b
    have := size_le_self r₁
    have := size_le_self r₂
    have := size_le_self c₁
    have := size_le_self c₂
    omega
  exact (length_bitEncode_list_le hE).trans
    (Nat.mul_le_mul (hS.trans ((length_centres_le i).trans hgrid)) (by omega))

/-! ### RECTANGULAR SPIRAL GALAXIES belongs to NP -/

/-- **RECTANGULAR SPIRAL GALAXIES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem rectangularSpiralGalaxies_mem_NP :
    rectangularSpiralGalaxiesDec ∈ Cslib.Complexity.NP := by
  classical
  have hcan : PolyCanonical Entry :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
        (polyCanonical_prod polyCanonical_nat polyCanonical_nat))))
  have hent : PolyDecodable Entry :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ RectangularSpiralGalaxiesFeasible i)
    (polyCanonical_list (polyCanonical_list polyCanonical_bool))
    (polyDecodable_list (polyDecodable_list polyDecodable_bool))
    (polyCanonical_list hcan) (polyDecodable_list hent) ?_ polyCheck (fun _ _ => check_sound)
    (Polynomial.X * (Polynomial.C 22 * Polynomial.X + Polynomial.C 11)) ?_
  · intro x
    cases hx : bitDecode (α := RectangularSpiralGalaxiesInstance) x <;>
      simp [rectangularSpiralGalaxiesDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨S, hc, hS⟩ := check_complete hw hf
    exact ⟨S, hc, by simpa using length_certificate_le hc hS⟩

end MetaMathlibExt.Complexity.NPComplete.RectangularSpiralGalaxies
