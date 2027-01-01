/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SpiralGalaxiesDefs

/-!
# Spiral Galaxies puzzles drawn from a marking function

A Spiral Galaxies puzzle on `R` rows and `C` columns of cells is determined by the function
telling which points of the doubled lattice carry a centre. This module describes the solutions of
such a puzzle by *owner maps*: a map sending every cell to the doubled coordinates of the centre
of its galaxy.

## Main declarations

* `board`: the puzzle drawn from a marking function.
* `wellFormed_board`: the puzzle is well formed when it has at least one row and one column.
* `exists_owner`: a solution gives an owner map, with the connectivity of the galaxies stated as
  an escape property.
* `feasible_of_owner`: an owner map whose galaxies descend to their centres gives a solution.
* `eq_board`: every well-formed puzzle is drawn from a marking function.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies

/- The puzzle on `R` rows and `C` columns of cells whose centres are the points `(a, b)` of the
doubled lattice with `mark a b = true`. -/
def board (R C : ℕ) (mark : ℕ → ℕ → Bool) : SpiralGalaxiesInstance :=
  (List.range (2 * R + 1)).map fun a => (List.range (2 * C + 1)).map fun b => mark a b

/- Two cells sharing a side. -/
def Beside (r c r' c' : ℕ) : Prop :=
  (r = r' ∧ (c + 1 = c' ∨ c' + 1 = c)) ∨ (c = c' ∧ (r + 1 = r' ∨ r' + 1 = r))

/- The closed square of the cell `(r, c)` contains the point `(a, b)` of the doubled lattice. -/
def Touches (r c a b : ℕ) : Prop :=
  2 * r ≤ a ∧ a ≤ 2 * r + 2 ∧ 2 * c ≤ b ∧ b ≤ 2 * c + 2

section

variable {R C : ℕ} {mark : ℕ → ℕ → Bool}

theorem length_board : (board R C mark).length = 2 * R + 1 := by simp [board]

theorem board_getD {a : ℕ} (ha : a < 2 * R + 1) :
    (board R C mark).getD a [] = (List.range (2 * C + 1)).map fun b => mark a b := by
  simp [board, List.getD, ha]

theorem length_board_row : ((board R C mark).getD 0 []).length = 2 * C + 1 := by
  rw [board_getD (by omega)]; simp

theorem rows_board : rows (board R C mark) = R := by
  rw [rows, length_board]; omega

theorem cols_board : cols (board R C mark) = C := by
  rw [cols, length_board_row]; omega

/- **The puzzle drawn from a marking function is well formed** when it has at least one row and
one column of cells. -/
theorem wellFormed_board (hR : 0 < R) (hC : 0 < C) : WellFormed (board R C mark) := by
  refine ⟨by rw [length_board]; omega, by rw [length_board]; omega,
    by rw [length_board_row]; omega, by rw [length_board_row]; omega, fun row hrow => ?_⟩
  rw [length_board_row]
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hrow
  simp

theorem mem_centres_board {k : ℕ × ℕ} :
    k ∈ centres (board R C mark) ↔ k.1 ≤ 2 * R ∧ k.2 ≤ 2 * C ∧ mark k.1 k.2 = true := by
  obtain ⟨a, b⟩ := k
  simp only [centres, length_board, length_board_row, List.mem_flatMap, List.mem_map,
    List.mem_filter, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha, b', ⟨hb, hm⟩, rfl, rfl⟩
    rw [board_getD ha] at hm
    simp only [List.getD, List.getElem?_map, List.getElem?_range hb, Option.map_some,
      Option.getD_some] at hm
    exact ⟨by omega, by omega, hm⟩
  · rintro ⟨ha, hb, hm⟩
    refine ⟨a, by omega, b, ⟨by omega, ?_⟩, rfl, rfl⟩
    rw [board_getD (by omega)]
    simpa only [List.getD, List.getElem?_map,
      List.getElem?_range (show b < 2 * C + 1 by omega), Option.map_some, Option.getD_some] using hm

theorem nodup_centres (i : SpiralGalaxiesInstance) : (centres i).Nodup := by
  unfold centres
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => ((List.nodup_range).filter _).map fun b b' h => (Prod.mk.inj h).2, ?_⟩
  refine List.Pairwise.imp_of_mem (fun {a a'} _ _ hne => ?_) List.nodup_range
  rw [Function.onFun, List.disjoint_left]
  rintro ⟨u, v⟩ h h'
  obtain ⟨_, _, h⟩ := List.mem_map.1 h
  obtain ⟨_, _, h'⟩ := List.mem_map.1 h'
  exact hne ((Prod.mk.inj h).1.trans (Prod.mk.inj h').1.symm)

/- **A solution gives an owner map.** From a solution of the puzzle drawn from `mark` one gets a
map `o` from cells to points of the doubled lattice such that the owner of a cell is a marked point,
every cell whose closed square contains a marked point is owned by it, ownership is invariant under
the point reflection about the owner, and a set of cells that meets a galaxy without containing it
has two side-adjacent cells of that galaxy, one inside the set and one outside. -/
theorem exists_owner (h : SpiralGalaxiesFeasible (board R C mark)) :
    ∃ o : ℕ → ℕ → ℕ × ℕ,
      (∀ r c, r < R → c < C →
        (o r c).1 ≤ 2 * R ∧ (o r c).2 ≤ 2 * C ∧ mark (o r c).1 (o r c).2 = true) ∧
      (∀ a b r c, a ≤ 2 * R → b ≤ 2 * C → mark a b = true → r < R → c < C → Touches r c a b →
        o r c = (a, b)) ∧
      (∀ r c a b, r < R → c < C → o r c = (a, b) →
        ∃ r' c', r' < R ∧ c' < C ∧ r' + r + 1 = a ∧ c' + c + 1 = b ∧ o r' c' = (a, b)) ∧
      ∀ (S : ℕ → ℕ → Prop) (k : ℕ × ℕ) (r c r' c' : ℕ), r < R → c < C → r' < R → c' < C →
        S r c → ¬ S r' c' → o r c = k → o r' c' = k →
          ∃ u v u' v', u < R ∧ v < C ∧ u' < R ∧ v' < C ∧ Beside u v u' v' ∧
            S u v ∧ ¬ S u' v' ∧ o u v = k ∧ o u' v' = k := by
  obtain ⟨g, hg⟩ := h
  have hr : rows (board R C mark) = R := rows_board
  have hc : cols (board R C mark) = C := cols_board
  -- the cells as pairs of natural numbers
  let cell (r c : ℕ) (h : r < R ∧ c < C) :
      Fin (rows (board R C mark)) × Fin (cols (board R C mark)) :=
    (⟨r, hr.symm ▸ h.1⟩, ⟨c, hc.symm ▸ h.2⟩)
  let o (r c : ℕ) : ℕ × ℕ :=
    if h : r < R ∧ c < C then (centres (board R C mark)).get (g (cell r c h)) else (0, 0)
  have ho (r c : ℕ) (h : r < R ∧ c < C) :
      o r c = (centres (board R C mark)).get (g (cell r c h)) := by simp only [o, h]; rfl
  have hinj (p q) (h : (centres (board R C mark)).get (g p) =
      (centres (board R C mark)).get (g q)) : g p = g q :=
    (nodup_centres _).injective_get h
  refine ⟨o, fun r c h₁ h₂ => ?_, fun a b r c ha hb hm h₁ h₂ ht => ?_,
    fun r c a b h₁ h₂ hab => ?_, fun S k r c r' c' h₁ h₂ h₃ h₄ hs hs' hk hk' => ?_⟩
  · rw [ho r c ⟨h₁, h₂⟩]
    exact mem_centres_board.1 (List.get_mem _ _)
  · obtain ⟨j, hj⟩ := List.get_of_mem (mem_centres_board.2 ⟨ha, hb, hm⟩ :
      (a, b) ∈ centres (board R C mark))
    have hcov := (hg j).1 (cell r c ⟨h₁, h₂⟩)
    simp only [hj] at hcov
    rw [ho r c ⟨h₁, h₂⟩, hcov ht.1 ht.2.1 ht.2.2.1 ht.2.2.2, hj]
  · obtain ⟨q, hq, hq₁, hq₂⟩ := (hg (g (cell r c ⟨h₁, h₂⟩))).2.1 (cell r c ⟨h₁, h₂⟩) rfl
    rw [← ho r c ⟨h₁, h₂⟩, hab] at hq₁ hq₂
    have hb₁ : (q.1 : ℕ) < R := q.1.2.trans_eq hr
    have hb₂ : (q.2 : ℕ) < C := q.2.2.trans_eq hc
    refine ⟨q.1, q.2, hb₁, hb₂, hq₁, hq₂, ?_⟩
    rw [ho _ _ ⟨hb₁, hb₂⟩, ← hab, ho r c ⟨h₁, h₂⟩]
    exact congrArg _ hq
  · have hcon := (hg (g (cell r c ⟨h₁, h₂⟩))).2.2
    have hsame : g (cell r' c' ⟨h₃, h₄⟩) = g (cell r c ⟨h₁, h₂⟩) := by
      apply hinj
      rw [← ho r c ⟨h₁, h₂⟩, ← ho r' c' ⟨h₃, h₄⟩, hk, hk']
    obtain ⟨w⟩ := hcon.preconnected ⟨cell r c ⟨h₁, h₂⟩, rfl⟩ ⟨cell r' c' ⟨h₃, h₄⟩, hsame⟩
    obtain ⟨d, -, hd₁, hd₂⟩ := w.exists_boundary_dart
      {x | S (x.1.1 : ℕ) (x.1.2 : ℕ)} hs hs'
    obtain ⟨⟨⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, hu₁⟩, ⟨⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩, hv₁⟩⟩, hadj⟩ := d
    rw [hr] at hu hu'
    rw [hc] at hv hv'
    refine ⟨u, v, u', v', hu, hv, hu', hv', ?_, hd₁, hd₂, ?_, ?_⟩
    · have hadj' := SimpleGraph.boxProd_adj.1 (SimpleGraph.comap_adj.1 hadj)
      rw [SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff, Fin.ext_iff] at hadj'
      change ((u + 1 = u' ∨ u' + 1 = u) ∧ v = v') ∨ ((v + 1 = v' ∨ v' + 1 = v) ∧ u = u') at hadj'
      unfold Beside
      omega
    · rw [ho u v ⟨hu, hv⟩, ← hk, ho r c ⟨h₁, h₂⟩]; exact congrArg _ hu₁
    · rw [ho u' v' ⟨hu', hv'⟩, ← hk, ho r c ⟨h₁, h₂⟩]; exact congrArg _ hv₁

/- **An owner map gives a solution.** An owner map `o` for the cells solves the puzzle drawn from
`mark` when the owner of a cell is a marked point, every cell whose closed square contains a marked
point is owned by it, ownership is invariant under the point reflection about the owner, and every
cell is the first cell whose closed square contains its owner or has a side-adjacent cell with the
same owner and a smaller rank. -/
theorem feasible_of_owner (hR : 0 < R) (hC : 0 < C) (o : ℕ → ℕ → ℕ × ℕ) (rank : ℕ → ℕ → ℕ)
    (hown : ∀ r c, r < R → c < C →
      (o r c).1 ≤ 2 * R ∧ (o r c).2 ≤ 2 * C ∧ mark (o r c).1 (o r c).2 = true)
    (hcov : ∀ a b r c, a ≤ 2 * R → b ≤ 2 * C → mark a b = true → r < R → c < C →
      Touches r c a b → o r c = (a, b))
    (hsym : ∀ r c, r < R → c < C → ∃ r' c', r' < R ∧ c' < C ∧ r' + r + 1 = (o r c).1 ∧
      c' + c + 1 = (o r c).2 ∧ o r' c' = o r c)
    (hcon : ∀ r c, r < R → c < C → (r = ((o r c).1 - 1) / 2 ∧ c = ((o r c).2 - 1) / 2) ∨
      ∃ r' c', r' < R ∧ c' < C ∧ Beside r c r' c' ∧ o r' c' = o r c ∧ rank r' c' < rank r c) :
    SpiralGalaxiesFeasible (board R C mark) := by
  have hr : rows (board R C mark) = R := rows_board
  have hc : cols (board R C mark) = C := cols_board
  have h1 (p : Fin (rows (board R C mark)) × Fin (cols (board R C mark))) : (p.1 : ℕ) < R :=
    p.1.2.trans_eq hr
  have h2 (p : Fin (rows (board R C mark)) × Fin (cols (board R C mark))) : (p.2 : ℕ) < C :=
    p.2.2.trans_eq hc
  have hex (p : Fin (rows (board R C mark)) × Fin (cols (board R C mark))) :
      ∃ j, (centres (board R C mark)).get j = o p.1 p.2 :=
    List.get_of_mem (mem_centres_board.2 (hown p.1 p.2 (h1 p) (h2 p)))
  choose g hg using hex
  have hiff (p) (j) : g p = j ↔ o p.1 p.2 = (centres (board R C mark)).get j := by
    rw [← hg p]
    exact ⟨fun h => h ▸ rfl, fun h => (nodup_centres _).injective_get h⟩
  refine ⟨g, fun j => ?_⟩
  obtain ⟨⟨a, b⟩, hj⟩ : ∃ k, (centres (board R C mark)).get j = k := ⟨_, rfl⟩
  have hjm := mem_centres_board.1 (hj ▸ List.get_mem (centres (board R C mark)) j)
  dsimp only at hjm
  obtain ⟨ha, hb, hm⟩ := hjm
  rw [hj]
  refine ⟨fun p h₁ h₂ h₃ h₄ => ?_, fun p hp => ?_, ?_⟩
  · rw [hiff, hj]
    exact hcov a b p.1 p.2 ha hb hm (h1 p) (h2 p) ⟨h₁, h₂, h₃, h₄⟩
  · rw [hiff, hj] at hp
    obtain ⟨r', c', hr', hc', h₁, h₂, h₃⟩ := hsym p.1 p.2 (h1 p) (h2 p)
    rw [hp] at h₁ h₂ h₃
    exact ⟨(⟨r', hr.symm ▸ hr'⟩, ⟨c', hc.symm ▸ hc'⟩), by rw [hiff, hj]; exact h₃, h₁, h₂⟩
  · -- the root is the first cell whose square contains the centre
    let root : Fin (rows (board R C mark)) × Fin (cols (board R C mark)) :=
      (⟨(a - 1) / 2, by omega⟩, ⟨(b - 1) / 2, by omega⟩)
    have hgroot : g root = j := by
      rw [hiff, hj]
      exact hcov a b ((a - 1) / 2) ((b - 1) / 2) ha hb hm (by omega) (by omega)
        ⟨by omega, by omega, by omega, by omega⟩
    let G := (SimpleGraph.pathGraph (rows (board R C mark)) □
      SimpleGraph.pathGraph (cols (board R C mark))).induce {p | g p = j}
    have key : ∀ n (p) (hp : g p = j), rank p.1 p.2 < n →
        G.Reachable ⟨p, hp⟩ ⟨root, hgroot⟩ := by
      intro n
      induction n with
      | zero => intro p hp hn; omega
      | succ n ih =>
        intro p hp hn
        have hop : o p.1 p.2 = (a, b) := by rw [← hj, ← hiff]; exact hp
        rcases hcon p.1 p.2 (h1 p) (h2 p) with h | ⟨r', c', hr', hc', hbe, ho', h⟩
        · rw [hop] at h
          obtain rfl : p = root := Prod.ext (Fin.ext h.1) (Fin.ext h.2)
          exact .refl _
        · let q : Fin (rows (board R C mark)) × Fin (cols (board R C mark)) :=
            (⟨r', hr.symm ▸ hr'⟩, ⟨c', hc.symm ▸ hc'⟩)
          have hq : g q = j := by rw [hiff, hj, ← hop]; exact ho'
          have hadj : G.Adj ⟨p, hp⟩ ⟨q, hq⟩ := by
            change (SimpleGraph.pathGraph _ □ SimpleGraph.pathGraph _).Adj p q
            rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj,
              Fin.ext_iff, Fin.ext_iff]
            change ((_ + 1 = r' ∨ r' + 1 = _) ∧ _ = c') ∨ ((_ + 1 = c' ∨ c' + 1 = _) ∧ _ = r')
            unfold Beside at hbe
            omega
          exact hadj.reachable.trans (ih q hq (by dsimp only [q]; omega))
    have : Nonempty {p | g p = j} := ⟨⟨root, hgroot⟩⟩
    exact ⟨fun p q =>
      (key _ p.1 p.2 (Nat.lt_succ_self _)).trans (key _ q.1 q.2 (Nat.lt_succ_self _)).symm⟩

/- **Every well-formed puzzle is drawn from a marking function**, which reads the entries of the
puzzle. -/
theorem eq_board {i : SpiralGalaxiesInstance} (h : WellFormed i) :
    i = board (rows i) (cols i) fun a b => (i.getD a []).getD b false := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  have hr : 2 * rows i + 1 = i.length := by unfold rows; omega
  have hc : 2 * cols i + 1 = (i.getD 0 []).length := by unfold cols; omega
  unfold board
  rw [hr, hc]
  refine List.ext_getElem (by simp) fun a ha _ => ?_
  simp only [List.getElem_map, List.getElem_range]
  have hrow := h₅ _ (List.getElem_mem ha)
  refine List.ext_getElem (by simp [hrow]) fun b hb _ => ?_
  simp [List.getD, ha, hb]

end

end MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies
