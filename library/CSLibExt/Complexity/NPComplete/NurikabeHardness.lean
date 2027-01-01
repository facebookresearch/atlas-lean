/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# NURIKABE is NP-complete

Source:
M. Holzer, A. Klein and M. Kutrib, "On the NP-completeness of the NURIKABE pencil puzzle and
variants thereof", Proceedings of the 3rd International Conference on Fun with Algorithms
(FUN 2004) (rules 1-4 and Theorem 1);
M. Holzer, A. Klein, M. Kutrib and O. Ruepp, "Computational complexity of NURIKABE",
Fundamenta Informaticae 110(1-4) (2011), 159-174, doi:10.3233/FI-2011-534;
first proved by B. McPhail, "The complexity of puzzles: NP-completeness results for Nurikabe
and Minesweeper", BA thesis, Reed College (2003).
-/
module

public import CSLibExt.Complexity.NPComplete.NurikabeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NURIKABE is NP-complete

Nurikabe is played on a finite rectangular grid, some of whose cells are labelled with natural
numbers. The cells are filled black or white so that (Holzer, Klein and Kutrib 2004):
1. cells containing numbers are filled white;
2. a natural number defines a number of connected white cells (linked horizontally or
   vertically); each area of white cells contains only one natural number, and the areas are
   separated by black cells;
3. all black cells are linked to be a connected area;
4. black cells cannot be linked to form a `2 × 2` square.

INSTANCE: an `m × n` grid with some cells labelled by natural numbers.
QUESTION: can the cells be filled so that rules 1-4 hold?

The grid is given row by row: entry `c` of row `r` is `0` for an unlabelled cell and `k ≥ 1`
for a cell labelled `k`. `WellFormed` requires `m, n ≥ 1` and rows of equal length. A filling
is a function `ℕ → ℕ → Bool` (`true` = black) read on the grid. Cells are `Fin m × Fin n`,
linked horizontally or vertically when adjacent in Mathlib's grid graph
`pathGraph m □ pathGraph n`. An area of white cells is a connected component
(`SimpleGraph.ConnectedComponent`) of the subgraph the grid graph induces on the white cells;
rule 2 says each such area contains exactly one labelled cell and has as many cells as its
label. Rule 3 is `SimpleGraph.Preconnected` of the subgraph induced on the black cells.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from
SAT (`Cslib.CookLevin.satDec`), the hardness half described in `WantedExt/README.md`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Nurikabe

open SimpleGraph Cslib.Complexity

/-! ### The rules in natural coordinates -/

private abbrev Pt := ℕ × ℕ

/-- Two cells share a side. -/
private def Side (x y : Pt) : Prop :=
  (x.1 = y.1 ∧ (x.2 + 1 = y.2 ∨ y.2 + 1 = x.2)) ∨ (x.2 = y.2 ∧ (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1))

section Link

variable {α : Type} {E : α → α → Prop} {L : α → ℕ} {S : Set α} {x y : α} {F : List α}

/-- `y` is reached from `x` along `E` inside `S`. -/
private abbrev Link (E : α → α → Prop) (S : Set α) : α → α → Prop :=
  Relation.ReflTransGen fun x y => E x y ∧ x ∈ S ∧ y ∈ S

/-- Rule 2 for the area of `x` in `S`: it holds exactly one number, which is its size. -/
private def Numbered (E : α → α → Prop) (L : α → ℕ) (S : Set α) (x : α) : Prop :=
  ∃ v, Link E S x v ∧ L v ≠ 0 ∧ (∀ w, Link E S x w → L w ≠ 0 → w = v) ∧
    {y | Link E S x y}.ncard = L v

private theorem Link.mem (h : Link E S x y) (hx : x ∈ S) : y ∈ S := by
  cases h with
  | refl => exact hx
  | tail _ h => exact h.2.2

private theorem mem_of_closed (hx : x ∈ F) (closed : ∀ y ∈ F, ∀ z ∈ S, E y z → z ∈ F)
    (h : Link E S x y) : y ∈ F := by
  induction h with
  | refl => exact hx
  | tail _ h ih => exact closed _ ih _ h.2.2 h.1

private theorem ncard_eq_length (hF : F.Nodup) (link : ∀ y ∈ F, Link E S x y) (hx : x ∈ F)
    (closed : ∀ y ∈ F, ∀ z ∈ S, E y z → z ∈ F) : {y | Link E S x y}.ncard = F.length := by
  classical
  rw [← List.toFinset_card_of_nodup hF, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simpa using ⟨mem_of_closed hx closed, link y⟩

private theorem Numbered.length_le (h : Numbered E L S x) (hF : F.Nodup)
    (link : ∀ y ∈ F, Link E S x y) {u : α} (hu : u ∈ F) (h0 : L u ≠ 0) :
    F.length ≤ L u ∧ ∀ w ∈ F, L w ≠ 0 → w = u := by
  classical
  obtain ⟨v, hv, h0', uniq, hc⟩ := h
  obtain rfl := uniq u (link u hu) h0
  refine ⟨?_, fun w hw => uniq w (link w hw)⟩
  rw [← hc, ← List.toFinset_card_of_nodup hF, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun y hy => link y (by simpa using hy))
    (Set.finite_of_ncard_ne_zero (hc ▸ h0'))

end Link

private theorem Link.symm {S : Set Pt} {x y : Pt} (h : Link Side S x y) : Link Side S y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head ⟨by unfold Side at *; omega, h.2.2, h.2.1⟩ ih

/-- Rules 1-4 for the white cells `W` and black cells `B` of a board with labels `L`. -/
private structure Rules (R C : ℕ) (L : Pt → ℕ) (W B : Set Pt) : Prop where
  sub : ∀ x ∈ W, x.1 < R ∧ x.2 < C
  num : ∀ x : Pt, x.1 < R → x.2 < C → L x ≠ 0 → x ∈ W
  area : ∀ x ∈ W, Numbered Side L W x
  sea : ∀ x ∈ B, ∀ y ∈ B, Link Side B x y
  pool : ∀ r c, r + 1 < R → c + 1 < C →
    (r, c) ∈ W ∨ (r, c + 1) ∈ W ∨ (r + 1, c) ∈ W ∨ (r + 1, c + 1) ∈ W

/-- The board with `R` rows and `C` columns whose labels are given by `L`. -/
private def board (R C : ℕ) (L : Pt → ℕ) : NurikabeInstance :=
  (List.range R).map fun r => (List.range C).map fun c => L (r, c)

section Board

variable {R C : ℕ} {L : Pt → ℕ}

private theorem rows_board : rows (board R C L) = R := by simp [rows, board]

private theorem cols_board (hR : 0 < R) : cols (board R C L) = C := by
  obtain ⟨R, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hR.ne'
  simp [cols, board, List.range_succ_eq_map]

private theorem wellFormed_board (hR : 0 < R) (hC : 0 < C) : WellFormed (board R C L) := by
  refine ⟨rows_board.symm ▸ hR, (cols_board hR).symm ▸ hC, fun row h => ?_⟩
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
  simp [cols_board hR]

/-- The cells of the board that the filling `p` gives the colour `b`. -/
private def shade (R C : ℕ) (p : ℕ → ℕ → Bool) (b : Bool) : Set Pt :=
  {x | x.1 < R ∧ x.2 < C ∧ p x.1 x.2 = b}

variable {p : ℕ → ℕ → Bool} {i : NurikabeInstance} {b : Bool}

private abbrev Tint (i : NurikabeInstance) (p : ℕ → ℕ → Bool) (b : Bool) :=
  {x : Fin (rows i) × Fin (cols i) // p x.1 x.2 = b}

private abbrev tint (i : NurikabeInstance) (p : ℕ → ℕ → Bool) (b : Bool) :
    SimpleGraph (Tint i p b) := (Grid i).induce {x | p x.1 x.2 = b}

private def pt (x : Tint i p b) : Pt := (x.1.1, x.1.2)

private theorem pt_injective : Function.Injective (pt : Tint i p b → Pt) := fun _ _ h =>
  Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))

private theorem adj_iff (u v : Tint i p b) : (tint i p b).Adj u v ↔ Side (pt u) (pt v) := by
  change (Grid i).Adj u.1 v.1 ↔ _
  simp only [Grid, boxProd_adj, pathGraph_adj, Side, pt, Fin.ext_iff]
  omega

private theorem mem_shade (hr : rows i = R) (hc : cols i = C) {x : Pt} :
    x ∈ shade R C p b ↔ ∃ u : Tint i p b, pt u = x := by
  subst hr hc
  exact ⟨fun h => ⟨⟨(⟨x.1, h.1⟩, ⟨x.2, h.2.1⟩), h.2.2⟩, rfl⟩,
    fun ⟨u, h⟩ => h ▸ ⟨u.1.1.isLt, u.1.2.isLt, u.2⟩⟩

private theorem reachable_iff (hr : rows i = R) (hc : cols i = C) (u v : Tint i p b) :
    (tint i p b).Reachable u v ↔ Link Side (shade R C p b) (pt u) (pt v) := by
  rw [reachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | @tail x y _ a ih => exact ih.tail ⟨(adj_iff x y).mp a, (mem_shade hr hc).mpr ⟨x, rfl⟩,
        (mem_shade hr hc).mpr ⟨y, rfl⟩⟩
  · intro h
    generalize hy : pt v = y at h
    induction h generalizing v with
    | refl => exact pt_injective hy ▸ .refl
    | tail _ h ih =>
      obtain ⟨w, hw⟩ := (mem_shade hr hc).mp h.2.1
      exact (ih w hw).tail ((adj_iff w v).mpr (hw ▸ hy ▸ h.1))

private theorem ncard_supp (hr : rows i = R) (hc : cols i = C) (u : Tint i p b) :
    ((tint i p b).connectedComponentMk u).supp.ncard =
      {y | Link Side (shade R C p b) (pt u) y}.ncard := by
  rw [← Set.ncard_image_of_injective _ pt_injective]
  congr 1
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (reachable_iff hr hc u v).mp (ConnectedComponent.exact hv).symm
  · intro hy
    obtain ⟨v, hv⟩ := (mem_shade hr hc).mp (Link.mem hy ((mem_shade hr hc).mpr ⟨u, rfl⟩))
    exact ⟨v, ConnectedComponent.sound ((reachable_iff hr hc u v).mpr (hv ▸ hy)).symm, hv⟩

private theorem solves_board_iff (hR : 0 < R) : Solves (board R C L) p ↔
    Rules R C L (shade R C p false) (shade R C p true) := by
  have hr : rows (board R C L) = R := rows_board
  have hc : cols (board R C L) = C := cols_board hR
  have lab (x) : label (board R C L) x = L (x.1, x.2) := by
    have h₁ := x.1.isLt.trans_eq hr
    have h₂ := x.2.isLt.trans_eq hc
    simp [label, board, h₁, h₂]
  generalize hi : board R C L = i at *
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨fun x hx => ⟨hx.1, hx.2.1⟩,
      fun x hr' hc' hx => ⟨hr', hc', h₁ (⟨x.1, hr ▸ hr'⟩, ⟨x.2, hc ▸ hc'⟩) (by rwa [lab])⟩,
      fun x hx => ?_, fun x hx y hy => ?_, fun r c hr' hc' => ?_⟩
    · obtain ⟨u, rfl⟩ := (mem_shade hr hc).mp hx
      obtain ⟨v, hv, h0, uniq, hn⟩ := h₂ (connectedComponentMk _ u)
      rw [lab] at h0 hn
      refine ⟨pt v, (reachable_iff hr hc u v).mp (ConnectedComponent.exact hv).symm, h0,
        fun w hw hl => ?_, (ncard_supp hr hc u).symm.trans hn⟩
      obtain ⟨z, rfl⟩ := (mem_shade hr hc).mp (Link.mem hw hx)
      exact congrArg pt (uniq z
        (ConnectedComponent.sound ((reachable_iff hr hc u z).mpr hw).symm) (by rwa [lab]))
    · obtain ⟨u, rfl⟩ := (mem_shade hr hc).mp hx
      obtain ⟨v, rfl⟩ := (mem_shade hr hc).mp hy
      exact (reachable_iff hr hc u v).mp (h₃ u v)
    · have h := h₄ r c (hr ▸ hr') (hc ▸ hc')
      by_contra hn
      simp only [shade, Set.mem_ofPred_eq, not_or, not_and, Bool.not_eq_false] at hn
      exact h ⟨hn.1 (by omega) (by omega), hn.2.1 (by omega) hc', hn.2.2.1 hr' (by omega),
        hn.2.2.2 hr' hc'⟩
  · rintro ⟨-, h₁, h₂, h₃, h₄⟩
    refine ⟨fun x hx => ?_, fun K => ?_, fun u v => ?_, fun r c hr' hc' => ?_⟩
    · rw [lab] at hx
      exact (h₁ _ (hr ▸ x.1.isLt) (hc ▸ x.2.isLt) hx).2.2
    · obtain ⟨u, rfl⟩ := K.exists_rep
      have hu : pt u ∈ shade R C p false := (mem_shade hr hc).mpr ⟨u, rfl⟩
      obtain ⟨v, hv, h0, uniq, hn⟩ := h₂ _ hu
      obtain ⟨z, rfl⟩ := (mem_shade hr hc).mp (Link.mem hv hu)
      refine ⟨z, ConnectedComponent.sound ((reachable_iff hr hc u z).mpr hv).symm,
        by rwa [lab], fun w hw hl => ?_, ((ncard_supp hr hc u).trans hn).trans (lab z.1).symm⟩
      rw [lab] at hl
      exact pt_injective (uniq _
        ((reachable_iff hr hc u w).mp (ConnectedComponent.exact hw).symm) hl)
    · exact (reachable_iff hr hc u v).mpr (h₃ _ ((mem_shade hr hc).mpr ⟨u, rfl⟩) _
        ((mem_shade hr hc).mpr ⟨v, rfl⟩))
    · rintro ⟨a, b, d, e⟩
      rcases h₄ r c (hr ▸ hr') (hc ▸ hc') with h | h | h | h <;> simp_all [shade]

end Board

/-! ### Refuting partial fillings of a tile -/

/- A tile has ten rows and ten columns. Its cell in row `r` and column `c` has the code
`12 * (r + 1) + (c + 1)`, which leaves a free code on every side of the tile. A set of cells is
stored as the bitmap of its codes. -/

private def near (k : ℕ) : List ℕ := [k + 1, k - 1, k + 12, k - 12]

private abbrev Near (k m : ℕ) : Prop := m ∈ near k

/-- The cells of a tile. -/
private def inside : ℕ := 0x7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe000

/-- The top left cells of the `2 × 2` squares of a tile. -/
private def corners : ℕ := 0x3fe3fe3fe3fe3fe3fe3fe3fe3fe000

private theorem inside_iff (k : ℕ) : inside.testBit k = true ↔
    (1 ≤ k / 12 ∧ k / 12 ≤ 10) ∧ 1 ≤ k % 12 ∧ k % 12 ≤ 10 := by
  by_cases h : k < 144
  · have : ∀ k < 144, (inside.testBit k = true ↔
        (1 ≤ k / 12 ∧ k / 12 ≤ 10) ∧ 1 ≤ k % 12 ∧ k % 12 ≤ 10) := by decide +kernel
    exact this k h
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : inside < 2 ^ 144)
      (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp
    omega

private theorem corners_iff (k : ℕ) : corners.testBit k = true ↔
    (1 ≤ k / 12 ∧ k / 12 ≤ 9) ∧ 1 ≤ k % 12 ∧ k % 12 ≤ 9 := by
  by_cases h : k < 144
  · have : ∀ k < 144, (corners.testBit k = true ↔
        (1 ≤ k / 12 ∧ k / 12 ≤ 9) ∧ 1 ≤ k % 12 ∧ k % 12 ≤ 9) := by decide +kernel
    exact this k h
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : corners < 2 ^ 144)
      (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp
    omega

/-- Rules 1, 2 and 4 inside a tile with labels `lab`, for the set `T` of its white cells. -/
private structure Local (lab : ℕ → ℕ) (T : Set ℕ) : Prop where
  sub : ∀ k ∈ T, inside.testBit k = true
  num : ∀ k, inside.testBit k = true → lab k ≠ 0 → k ∈ T
  area : ∀ k ∈ T, Numbered Near lab T k
  pool : ∀ k, corners.testBit k = true → k ∈ T ∨ k + 1 ∈ T ∨ k + 12 ∈ T ∨ k + 13 ∈ T

/-- The cells linked to `todo` in the bitmap `W`, added to `seen`. -/
private def region (W : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | n + 1, k :: todo, seen =>
    let new := (near k).filter fun m => W.testBit m && !seen.contains m
    region W n (new ++ todo) (new ++ seen)

private theorem region_spec {W : ℕ} {S : Set ℕ} {Q : ℕ → Prop}
    (hW : ∀ k, W.testBit k = true → k ∈ S) (hS : ∀ k ∈ S, inside.testBit k = true)
    (hQ : ∀ k ∈ S, Q k → ∀ m ∈ S, Near k m → Q m) (n : ℕ) (todo seen : List ℕ)
    (hs : seen.Nodup) (link : ∀ y ∈ seen, y ∈ S ∧ Q y) (sub : todo ⊆ seen) :
    (region W n todo seen).Nodup ∧ seen ⊆ region W n todo seen ∧
      ∀ y ∈ region W n todo seen, y ∈ S ∧ Q y := by
  induction n generalizing todo seen with
  | zero => exact ⟨hs, List.Subset.refl _, link⟩
  | succ n ih =>
    cases todo with
    | nil => exact ⟨hs, List.Subset.refl _, link⟩
    | cons k todo =>
      let new := (near k).filter fun m => W.testBit m && !seen.contains m
      obtain ⟨hk, lk⟩ := link k (sub (by simp))
      have hn : ∀ m ∈ new, m ∈ near k ∧ m ∈ S ∧ m ∉ seen := fun m hm => by
        simp only [new, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
          List.contains_eq_mem, decide_eq_false_iff_not] at hm
        exact ⟨hm.1, hW m hm.2.1, hm.2.2⟩
      have nd : (near k).Nodup := by
        have := (inside_iff k).mp (hS k hk)
        simp [near]
        omega
      obtain ⟨a, b, c⟩ := ih (new ++ todo) (new ++ seen)
        (List.nodup_append'.mpr ⟨nd.filter _, hs, fun m hm => (hn m hm).2.2⟩)
        (fun y hy => (List.mem_append.mp hy).elim
          (fun h => ⟨(hn y h).2.1, hQ k hk lk y (hn y h).2.1 (hn y h).1⟩) (link y))
        (List.append_subset.mpr ⟨List.subset_append_left _ _,
          fun y hy => List.mem_append_right _ (sub (List.mem_cons_of_mem _ hy))⟩)
      exact ⟨a, fun y hy => b (List.mem_append_right _ hy), c⟩

private theorem region_link {W : ℕ} {S : Set ℕ} (hW : ∀ k, W.testBit k = true → k ∈ S)
    (hS : ∀ k ∈ S, inside.testBit k = true) {x : ℕ} (hx : x ∈ S) :
    (region W 12 [x] [x]).Nodup ∧ x ∈ region W 12 [x] [x] ∧
      ∀ y ∈ region W 12 [x] [x], y ∈ S ∧ Link Near S x y := by
  obtain ⟨a, b, c⟩ := region_spec (Q := Link Near S x) hW hS
    (fun k hk l m hm e => l.tail ⟨e, hk, hm⟩) 12 [x] [x] (by simp)
    (fun y hy => by obtain rfl := List.mem_singleton.mp hy; exact ⟨hx, .refl⟩)
    (List.Subset.refl _)
  exact ⟨a, b (by simp), c⟩

/-- With the cells `W` white and `B` black, the area of the white cell `x` breaks rule 2. -/
private def bad (lab : ℕ → ℕ) (W B x : ℕ) : Bool :=
  let F := region W 12 [x] [x]
  let closed := F.all fun k => (near k).all fun m => F.contains m || B.testBit m
  match F.filter fun k => lab k != 0 with
  | [] => closed
  | [v] => decide (lab v < F.length) || (closed && lab v != F.length)
  | _ => true

/-- With the cells `W` white and `B` black, rule 2 or rule 4 is broken next to `u`. -/
private def drowned (lab : ℕ → ℕ) (W B u : ℕ) : Bool :=
  ([u, u - 1, u - 12, u - 13].any fun k => corners.testBit k && B.testBit k && B.testBit (k + 1) &&
    B.testBit (k + 12) && B.testBit (k + 13)) ||
  (near u).any fun k => W.testBit k && bad lab W B k

/-- A refutation by cases: the list names the cells to branch on, in the order in which they are
met when the white case is treated first. The result is the unused part of the list. -/
private def refute (lab : ℕ → ℕ) : ℕ → List ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, _, _, _ => none
  | _ + 1, [], _, _ => none
  | n + 1, u :: l, W, B =>
    (if bad lab (W ||| 2 ^ u) B u then some l else refute lab n l (W ||| 2 ^ u) B).bind fun l =>
      if drowned lab W (B ||| 2 ^ u) u then some l else refute lab n l W (B ||| 2 ^ u)

section Refute

variable {lab : ℕ → ℕ} {T : Set ℕ} {W B : ℕ}

private theorem mem_labelled {F : List ℕ} {u : ℕ} :
    u ∈ F.filter (fun k => lab k != 0) ↔ u ∈ F ∧ lab u ≠ 0 := by simp

private theorem Local.not_bad (h : Local lab T) (hW : ∀ k, W.testBit k = true → k ∈ T)
    (hB : ∀ k, B.testBit k = true → k ∉ T) {x : ℕ} (hx : x ∈ T) : bad lab W B x = false := by
  obtain ⟨nd, hx', link⟩ := region_link hW h.sub hx
  unfold bad
  generalize region W 12 [x] [x] = F at *
  have link := fun y hy => (link y hy).2
  have hc : (F.all fun k => (near k).all fun m => F.contains m || B.testBit m) = true →
      ∃ u ∈ F, lab u ≠ 0 ∧ F.length = lab u := fun hc => by
    have closed : ∀ y ∈ F, ∀ z ∈ T, Near y z → z ∈ F := fun y hy z hz e => by
      have := List.all_eq_true.mp (List.all_eq_true.mp hc y hy) z e
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this
      exact this.resolve_right fun hb => hB z hb hz
    obtain ⟨v, hv, h0, -, hn⟩ := h.area x hx
    exact ⟨v, mem_of_closed hx' closed hv, h0, (ncard_eq_length nd link hx' closed).symm.trans hn⟩
  have le {u : ℕ} := (h.area x hx).length_le nd link (u := u)
  dsimp only
  generalize hG : F.filter (fun k => lab k != 0) = G at *
  have mem {u : ℕ} : u ∈ G ↔ u ∈ F ∧ lab u ≠ 0 := hG ▸ mem_labelled
  match G with
  | [] =>
    refine Bool.eq_false_iff.mpr fun e => ?_
    obtain ⟨u, hu, h0, -⟩ := hc e
    simpa using mem.mpr ⟨hu, h0⟩
  | [v] =>
    obtain ⟨hv, h0⟩ := mem.mp (List.mem_singleton_self v)
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff,
      bne_eq_false_iff_eq]
    refine ⟨by have := (le hv h0).1; omega, ?_⟩
    rcases Bool.eq_false_or_eq_true (F.all fun k => (near k).all fun m =>
      F.contains m || B.testBit m) with e | e
    · obtain ⟨u, hu, h1, e'⟩ := hc e
      exact .inr (((le hv h0).2 u hu h1) ▸ e'.symm)
    · exact .inl e
  | v :: w :: G =>
    obtain ⟨hv, h0⟩ := mem.mp (show v ∈ v :: w :: G by simp)
    obtain ⟨hw, h1⟩ := mem.mp (show w ∈ v :: w :: G by simp)
    have nd' : (v :: w :: G).Nodup := hG ▸ nd.filter _
    simp only [List.nodup_cons, List.mem_cons, not_or] at nd'
    exact absurd ((le hv h0).2 w hw h1).symm nd'.1.1

private theorem bits_or {S : Set ℕ} {A u : ℕ} (hA : ∀ k, A.testBit k = true → k ∈ S)
    (hu : u ∈ S) : ∀ k, (A ||| 2 ^ u).testBit k = true → k ∈ S := fun k hk => by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hk
  exact hk.elim (hA k) fun e => e ▸ hu

private theorem Local.refuted (h : Local lab T) (n : ℕ) (l : List ℕ) (W B : ℕ)
    (hW : ∀ k, W.testBit k = true → k ∈ T) (hB : ∀ k, B.testBit k = true → k ∉ T) :
    refute lab n l W B = none := by
  induction n generalizing l W B with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons u l =>
      by_cases hu : u ∈ T
      · have hW' := bits_or hW hu
        simp [refute, h.not_bad hW' hB hu, ih l _ B hW' hB]
      · have hB' := bits_or (S := Tᶜ) hB hu
        have dry : drowned lab W (B ||| 2 ^ u) u = false := by
          refine Bool.or_eq_false_iff.mpr ⟨?_, ?_⟩ <;>
            refine List.any_eq_false.mpr fun k _ => ?_ <;>
            simp only [Bool.and_eq_true, not_and, Bool.not_eq_true]
          · rintro ⟨⟨⟨c, a⟩, b⟩, d⟩
            refine Bool.eq_false_iff.mpr fun e => ?_
            rcases h.pool k c with t | t | t | t
            exacts [hB' _ a t, hB' _ b t, hB' _ d t, hB' _ e t]
          · exact fun hk => h.not_bad hW hB' (hW k hk)
        simp only [refute, dry, Bool.false_eq_true, ite_false]
        cases (if bad lab (W ||| 2 ^ u) B u = true then some l
          else refute lab n l (W ||| 2 ^ u) B) with
        | none => rfl
        | some l' => exact ih l' W _ hW hB'

end Refute

/-! ### The tiles -/

/-- The kinds of tiles: one that starts every clause, one that ends it, and between them one for
each variable, which depends on the occurrence of the variable in the clause. -/
private inductive Kind
  | start
  | stop
  | slot (o : Option Bool)

private theorem Kind.all {P : Kind → Prop} (h₁ : P .start) (h₂ : P .stop) (h₃ : P (.slot none))
    (h₄ : P (.slot (some false))) (h₅ : P (.slot (some true))) : ∀ t, P t
  | .start => h₁
  | .stop => h₂
  | .slot none => h₃
  | .slot (some false) => h₄
  | .slot (some true) => h₅

/-- The labels of a tile, row by row. -/
private def tile : Kind → List (List ℕ)
  | .start =>
    [[1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  | .stop =>
    [[1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  | .slot none =>
    [[1, 0, 1, 0, 1, 0, 0, 0, 1, 0],
     [0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
     [1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
     [0, 0, 3, 0, 0, 0, 0, 4, 0, 0],
     [1, 0, 0, 0, 0, 0, 4, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 2, 0, 3, 0, 0, 0, 0, 2, 0],
     [0, 0, 0, 0, 2, 0, 0, 0, 0, 0],
     [1, 0, 1, 0, 0, 0, 2, 0, 1, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  | .slot (some false) =>
    [[1, 0, 1, 0, 1, 0, 0, 0, 1, 0],
     [0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
     [1, 0, 3, 0, 2, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 4, 0, 0],
     [1, 0, 0, 0, 0, 0, 3, 0, 0, 0],
     [0, 0, 0, 2, 0, 0, 0, 0, 0, 0],
     [0, 2, 0, 0, 0, 0, 0, 0, 2, 0],
     [0, 0, 0, 3, 0, 0, 0, 0, 0, 0],
     [1, 0, 1, 0, 0, 0, 2, 0, 1, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  | .slot (some true) =>
    [[1, 0, 1, 0, 1, 0, 0, 0, 1, 0],
     [0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
     [1, 0, 2, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 3, 0, 0],
     [1, 0, 0, 3, 0, 3, 0, 0, 1, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 2, 0, 0, 0, 3, 0, 0, 2, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [1, 0, 0, 3, 0, 0, 2, 0, 1, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- Sets of cells of a tile that cannot all be white, each with a refutation. -/
private def cuts : Kind → List (List ℕ × List ℕ)
  | .start => [
    ([106], [94, 105, 118]),
    ([94], [93])]
  | .stop => [
    ([85], [85])]
  | .slot none => [
    ([19, 127], [
      112, 55, 42, 116, 105, 43, 53, 103, 89, 123, 126, 114, 54, 66, 113, 102, 92, 91, 90, 78,
      104, 91, 79, 90, 78, 125, 124]),
    ([85, 94, 19], [
      92, 38, 89, 68, 27, 81, 14, 42, 53, 62, 87, 74, 25, 100, 43, 55, 26, 76, 54, 39, 66, 79,
      65, 91, 78, 63, 64, 52, 75, 77, 90, 102, 80, 91, 103, 90, 78, 102]),
    ([85, 94, 127], [
      42, 103, 92, 105, 14, 89, 53, 25, 74, 38, 62, 100, 27, 55, 116, 26, 87, 76, 39, 104, 91,
      75, 77, 64, 66, 90, 78, 79, 102, 79, 78, 65, 54, 63, 52, 64, 77, 65]),
    ([106], [105, 118, 94]),
    ([128], [127, 116, 129])]
  | .slot (some false) => [
    ([19, 127], [
      105, 40, 88, 116, 55, 99, 126, 103, 43, 29, 114, 112, 68, 123, 101, 113, 89, 102, 42, 54,
      53, 92, 91, 90, 78, 66, 79, 104, 91, 79, 66, 78, 65, 90, 77, 66, 90, 78, 53, 54, 125, 124]),
    ([85, 94, 19], [
      29, 112, 116, 40, 38, 105, 27, 99, 92, 81, 88, 43, 62, 74, 55, 123, 101, 51, 68, 53, 42,
      54, 42, 54, 75, 77, 64, 103, 127, 91, 102, 114, 89, 113, 126, 125, 124, 125, 124, 79, 66,
      78, 90, 65, 80, 104, 91, 79, 66, 65, 90, 102, 66, 89, 78, 63, 64, 77, 52, 65]),
    ([106], [118, 105, 94]),
    ([128], [127, 116, 129])]
  | .slot (some true) => [
    ([19, 127], [
      16, 68, 103, 62, 116, 27, 38, 126, 29, 114, 78, 105, 65, 30, 110, 49, 43, 81, 121, 40, 51,
      41, 52, 42, 50, 54, 63, 67, 92, 80, 79, 91, 104, 91, 79, 102, 89, 76, 88, 113, 101, 100,
      111, 98, 87, 99, 99, 87, 100, 111, 124, 122, 123, 123, 125, 101, 124, 100, 77, 75, 88, 87,
      100, 101, 113, 80, 28, 51, 52, 41, 54, 53, 42, 67, 55, 42, 53]),
    ([85, 94, 127], [
      110, 65, 126, 38, 16, 98, 116, 62, 114, 29, 68, 103, 78, 92, 27, 49, 81, 105, 87, 104, 91,
      51, 40, 28, 41, 79, 67, 54, 53, 42, 80, 67, 55, 54, 42, 53, 50, 63, 76, 88, 111, 113, 99,
      100, 125, 124, 99, 100, 124, 113, 125, 89, 88, 102, 101, 113, 111, 99, 100, 99, 100, 77,
      88, 100, 111, 99]),
    ([106], [94, 105, 118]),
    ([128], [127, 116, 129])]

/-- The white cells of the tile of a variable with the value `x`, where `c` tells whether the clause
has a true literal before it. -/
private def fill : Option Bool → Bool → Bool → ℕ
  | none, false, false => 0x802aa0203560582c23182aa08022a000
  | none, false, true => 0x802aa0206940b42c23182aa08022a000
  | none, true, false => 0x2aa0a03160582c235822a0802aa000
  | none, true, true => 0x2aa0a06140b42c235822a0802aa000
  | some false, false, false => 0x802aa0306860b028a3282aa08022a000
  | some false, false, true => 0x802aa0306840b428a3282aa08022a000
  | some false, true, false => 0x2aa0b03060582c231826a0802aa000
  | some false, true, true => 0x2aa0b06040b42c231826a0802aa000
  | some true, false, false => 0x802ba0003760082da14031a0c022a000
  | some true, false, true => 0x802ba0006ec0102da14031a0c022a000
  | some true, true, false => 0x2da0106c609025a14035a0802aa000
  | some true, true, true => 0x2da0106c409425a14035a0802aa000

/-- The label of the cell `k` of the tile `t`. -/
private def lab (t : Kind) (k : ℕ) : ℕ := ((tile t).getD (k / 12 - 1) []).getD (k % 12 - 1) 0

private def codes : List ℕ := (List.range 144).filter fun k => inside.testBit k

private def numbers (t : Kind) : List ℕ := codes.filter fun k => lab t k != 0

private def bits (l : List ℕ) : ℕ := l.foldl (fun A k => A ||| 2 ^ k) 0

private def outside : ℕ := (2 ^ 144 - 1) ^^^ inside

private theorem mem_codes {k : ℕ} : k ∈ codes ↔ inside.testBit k = true := by
  simp only [codes, List.mem_filter, List.mem_range, and_iff_right_iff_imp]
  intro h
  have := (inside_iff k).mp h
  omega

private theorem mem_of_bits {l : List ℕ} {k : ℕ} (h : (bits l).testBit k = true) : k ∈ l := by
  suffices ∀ (l : List ℕ) A, (l.foldl (fun A k => A ||| 2 ^ k) A).testBit k = true →
      A.testBit k = true ∨ k ∈ l by simpa using this l 0 h
  intro l
  induction l with
  | nil => exact fun A h => .inl h
  | cons a l ih =>
    intro A h
    rcases ih _ h with h | h
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
      exact h.imp_right fun e => by simp [e]
    · exact .inr (List.mem_cons_of_mem _ h)

private theorem cuts_refuted : ∀ t, ((cuts t).all fun q =>
    (refute (lab t) 300 q.2 (bits (numbers t ++ q.1)) outside).isSome) = true :=
  Kind.all (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private theorem Local.cut {t : Kind} {T : Set ℕ} (h : Local (lab t) T) {w : List ℕ}
    (hw : w ∈ (cuts t).map Prod.fst) : ¬ ∀ k ∈ w, k ∈ T := fun hT => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
  have e := List.all_eq_true.mp (cuts_refuted t) q hq
  rw [h.refuted] at e
  · exact Bool.false_ne_true e
  · intro k hk
    rcases List.mem_append.mp (mem_of_bits hk) with hk | hk
    · obtain ⟨hk, h0⟩ := List.mem_filter.mp hk
      exact h.num k (mem_codes.mp hk) (by simpa using h0)
    · exact hT k hk
  · intro k hk hm
    have : (outside &&& inside).testBit k = true := by simp [hk, h.sub k hm]
    simp [show outside &&& inside = 0 by decide] at this

/-! ### The fillings of the tiles -/

/-- Whether a clause has met a true literal after the tile `t`, if `c` says so before it and the
variable has the value `x`. -/
private def next (t : Kind) (x c : Bool) : Bool :=
  match t with
  | .slot (some b) => c || x == b
  | _ => c

/-- The states in which the tile `t` is used. -/
private def legal (t : Kind) (x c : Bool) : Bool :=
  match t with
  | .start => x && !c
  | .stop => x && c
  | .slot _ => true

/-- The white cells of the tile `t`. -/
private def white (t : Kind) (x c : Bool) : ℕ :=
  match t with
  | .slot o => fill o x c
  | t => bits (numbers t)

/-- Black cells of the tile `t` beside a black cell of the next tile of the clause or, if `t` ends
the clause, of the tile below. -/
private def exits (t : Kind) : List ℕ :=
  match t with
  | .stop => [130]
  | _ => [34, 58, 82, 106, 130]

/-- The area of the cell `k` keeps rule 2 if `w` are the white cells of the tile `t`. -/
private def dry (t : Kind) (w k : ℕ) : Bool :=
  let F := region w 12 [k] [k]
  (F.all fun m => (near m).all fun l => F.contains l || !w.testBit l) &&
    match F.filter fun m => lab t m != 0 with
    | [u] => lab t u == F.length
    | _ => false

/-- The filling of the tile `t` keeps rules 1, 2 and 4, has the colours on its four sides that its
neighbours expect, and links every black cell to the exits. -/
private def fits (t : Kind) (x c : Bool) : Bool :=
  let w := white t x c
  w ||| inside == inside &&
  (codes.all fun k => (lab t k == 0 || w.testBit k) && (!w.testBit k || dry t w k) &&
    (!corners.testBit k || w.testBit k || w.testBit (k + 1) || w.testBit (k + 12) ||
      w.testBit (k + 13))) &&
  ((List.range 10).all fun i =>
    w.testBit (12 * i + 13) == (if i = 6 then !c else i % 2 == 0) &&
    w.testBit (12 * i + 22) == (i == 6 && next t x c) &&
    w.testBit (i + 13) == (if i = 6 then x else i % 2 == 0) &&
    w.testBit (i + 121) == (i == 6 && !x)) &&
  (exits t).all (!w.testBit ·) &&
  (let F := region (inside ^^^ w) 80 (exits t) (exits t)
   codes.all fun k => w.testBit k || F.contains k)

private theorem fits_legal : ∀ t x c, legal t x c = true → fits t x c = true :=
  Kind.all (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- What `fits` checks, for the white cells `w`. -/
private structure Fits (t : Kind) (x c : Bool) (w : ℕ) : Prop where
  sub : ∀ k, w.testBit k = true → inside.testBit k = true
  num : ∀ k, inside.testBit k = true → lab t k ≠ 0 → w.testBit k = true
  area : ∀ k, w.testBit k = true → Numbered Near (lab t) {m | w.testBit m = true} k
  pool : ∀ k, corners.testBit k = true → w.testBit k = true ∨ w.testBit (k + 1) = true ∨
    w.testBit (k + 12) = true ∨ w.testBit (k + 13) = true
  left : ∀ i < 10, w.testBit (12 * i + 13) = if i = 6 then !c else i % 2 == 0
  right : ∀ i < 10, w.testBit (12 * i + 22) = (i == 6 && next t x c)
  top : ∀ i < 10, w.testBit (i + 13) = if i = 6 then x else i % 2 == 0
  bottom : ∀ i < 10, w.testBit (i + 121) = (i == 6 && !x)
  shore : ∀ k ∈ exits t, w.testBit k = false
  sea : ∀ k, inside.testBit k = true → w.testBit k = false →
    k ∈ region (inside ^^^ w) 80 (exits t) (exits t)

private theorem numbered_of_dry {t : Kind} {w k : ℕ}
    (hw : ∀ m, w.testBit m = true → inside.testBit m = true) (hk : w.testBit k = true)
    (h : dry t w k = true) : Numbered Near (lab t) {m | w.testBit m = true} k := by
  obtain ⟨nd, hx, link⟩ := region_link (S := {m | w.testBit m = true}) (fun _ h => h) hw hk
  have link := fun y hy => (link y hy).2
  unfold dry at h
  generalize region w 12 [k] [k] = F at *
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_eq_mem,
    decide_eq_true_eq, Bool.not_eq_true'] at h
  have closed : ∀ y ∈ F, ∀ z, w.testBit z = true → Near y z → z ∈ F := fun y hy z hz e =>
    (h.1 y hy z e).resolve_right (by simp [hz])
  have mem := @mem_labelled (lab t) F
  have h := h.2
  split at h
  · rename_i u hu
    rw [hu] at mem
    obtain ⟨hu, h0⟩ := mem.mp (List.mem_singleton_self u)
    exact ⟨u, link u hu, h0, fun v hv h1 =>
      List.mem_singleton.mp (mem.mpr ⟨mem_of_closed hx closed hv, h1⟩),
      (ncard_eq_length nd link hx closed).trans (beq_iff_eq.mp h).symm⟩
  · simp at h

private theorem fits_spec {t : Kind} {x c : Bool} (h : legal t x c = true) :
    Fits t x c (white t x c) := by
  have h := fits_legal t x c h
  simp only [fits, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq, List.mem_range, mem_codes] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  have sub (k : ℕ) (hk : (white t x c).testBit k = true) : inside.testBit k = true := by
    rw [← h₁, Nat.testBit_or, hk, Bool.true_or]
  refine ⟨sub, fun k hk h0 => (h₂ k hk).1.1.resolve_left h0, fun k hk =>
    numbered_of_dry sub hk ((h₂ k (sub k hk)).1.2.resolve_left (by simp [hk])), fun k hk => ?_,
    fun i hi => (h₃ i hi).1.1.1, fun i hi => (h₃ i hi).1.1.2, fun i hi => (h₃ i hi).1.2,
    fun i hi => (h₃ i hi).2, h₄, fun k hk hw => (h₅ k hk).resolve_left (by simp [hw])⟩
  have := (h₂ k ((inside_iff k).mpr (by have := (corners_iff k).mp hk; omega))).2
  simpa only [hk, Bool.true_eq_false, false_or, or_assoc] using this

/-! ### Tiles on the board -/

/-- The cell with code `k` of the tile in row `j` and column `i` of tiles. -/
private def cell (j i k : ℕ) : Pt := (10 * j + (k / 12 - 1), 10 * i + (k % 12 - 1))

/-- The codes of the cells of a tile that lie in `W`. -/
private def part (W : Set Pt) (j i : ℕ) : Set ℕ := {k | inside.testBit k = true ∧ cell j i k ∈ W}

private theorem cell_inj {j i k j' i' m : ℕ} (hk : inside.testBit k = true)
    (hm : inside.testBit m = true) (h : cell j i k = cell j' i' m) : j = j' ∧ i = i' ∧ k = m := by
  rw [inside_iff] at hk hm
  simp only [cell, Prod.mk.injEq] at h
  omega

private theorem exists_cell (x : Pt) : ∃ j i k, inside.testBit k = true ∧ x = cell j i k := by
  refine ⟨x.1 / 10, x.2 / 10, 12 * (x.1 % 10) + x.2 % 10 + 13, (inside_iff _).mpr (by omega),
    Prod.ext ?_ ?_⟩ <;> simp only [cell] <;> omega

private theorem side_near {j i k m : ℕ} (hk : inside.testBit k = true)
    (hm : inside.testBit m = true) (h : Near k m) : Side (cell j i k) (cell j i m) := by
  rw [inside_iff] at hk hm
  simp only [Near, near, List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [Side, cell]
  omega

/-- No two neighbouring cells of `W` lie in different tiles. -/
private structure Apart (W : Set Pt) : Prop where
  right : ∀ j i r, r < 10 → cell j i (12 * r + 22) ∈ W → cell j (i + 1) (12 * r + 13) ∉ W
  below : ∀ j i c, c < 10 → cell j i (c + 121) ∈ W → cell (j + 1) i (c + 13) ∉ W

section Apart

variable {W : Set Pt} {j i k : ℕ}

private theorem Apart.step (h : Apart W) (hk : k ∈ part W j i) {z : Pt} (hz : z ∈ W)
    (hs : Side (cell j i k) z) : ∃ m ∈ part W j i, Near k m ∧ z = cell j i m := by
  obtain ⟨hk, hkW⟩ := hk
  have hin := (inside_iff k).mp hk
  obtain ⟨a, b⟩ := z
  simp only [Side, cell] at hs
  have eq {j' i' m : ℕ} (h₁ : a = 10 * j' + (m / 12 - 1)) (h₂ : b = 10 * i' + (m % 12 - 1)) :
      (a, b) = cell j' i' m := Prod.ext h₁ h₂
  have key (m : ℕ) (e : Near k m) (hm : (1 ≤ m / 12 ∧ m / 12 ≤ 10) ∧ 1 ≤ m % 12 ∧ m % 12 ≤ 10)
      (h' : a = 10 * j + (m / 12 - 1) ∧ b = 10 * i + (m % 12 - 1)) :
      ∃ m ∈ part W j i, Near k m ∧ (a, b) = cell j i m :=
    ⟨m, ⟨(inside_iff m).mpr hm, eq h'.1 h'.2 ▸ hz⟩, e, eq h'.1 h'.2⟩
  rcases hs with ⟨h₁, h₂ | h₂⟩ | ⟨h₁, h₂ | h₂⟩
  · by_cases e : k % 12 = 10
    · refine (h.right j i (k / 12 - 1) (by omega) ?_ ?_).elim
      · rwa [show 12 * (k / 12 - 1) + 22 = k by omega]
      · rwa [← eq (by omega) (by omega)]
    · exact key (k + 1) (by simp [Near, near]) (by omega) (by omega)
  · by_cases e : k % 12 = 1
    · refine (h.right j (i - 1) (k / 12 - 1) (by omega) ?_ ?_).elim
      · rwa [← eq (by omega) (by omega)]
      · rwa [show i - 1 + 1 = i by omega, show 12 * (k / 12 - 1) + 13 = k by omega]
    · exact key (k - 1) (by simp [Near, near]) (by omega) (by omega)
  · by_cases e : k / 12 = 10
    · refine (h.below j i (k % 12 - 1) (by omega) ?_ ?_).elim
      · rwa [show k % 12 - 1 + 121 = k by omega]
      · rwa [← eq (by omega) (by omega)]
    · exact key (k + 12) (by simp [Near, near]) (by omega) (by omega)
  · by_cases e : k / 12 = 1
    · refine (h.below (j - 1) i (k % 12 - 1) (by omega) ?_ ?_).elim
      · rwa [← eq (by omega) (by omega)]
      · rwa [show j - 1 + 1 = j by omega, show k % 12 - 1 + 13 = k by omega]
    · exact key (k - 12) (by simp [Near, near]) (by omega) (by omega)

private theorem Apart.link_iff (h : Apart W) (hk : k ∈ part W j i) (z : Pt) :
    Link Side W (cell j i k) z ↔ ∃ m, z = cell j i m ∧ Link Near (part W j i) k m := by
  constructor
  · intro l
    induction l with
    | refl => exact ⟨k, rfl, .refl⟩
    | tail _ s ih =>
      obtain ⟨m, rfl, l⟩ := ih
      obtain ⟨m', hm', e, rfl⟩ := h.step (l.mem hk) s.2.2 s.1
      exact ⟨m', rfl, l.tail ⟨e, l.mem hk, hm'⟩⟩
  · rintro ⟨m, rfl, l⟩
    exact Relation.ReflTransGen.lift (cell j i)
      (fun _ _ s => ⟨side_near s.2.1.1 s.2.2.1 s.1, s.2.1.2, s.2.2.2⟩) _ _ l

/-- The areas of a set that keeps the tiles apart can be numbered tile by tile. -/
private theorem Apart.numbered_iff (h : Apart W) (hk : k ∈ part W j i) {L : Pt → ℕ} {l : ℕ → ℕ}
    (hL : ∀ m, inside.testBit m = true → L (cell j i m) = l m) :
    Numbered Side L W (cell j i k) ↔ Numbered Near l (part W j i) k := by
  have card : {y | Link Side W (cell j i k) y}.ncard =
      {m | Link Near (part W j i) k m}.ncard := by
    rw [← Set.InjOn.ncard_image (f := cell j i)
      fun a ha b hb e => (cell_inj (Link.mem ha hk).1 (Link.mem hb hk).1 e).2.2]
    congr 1
    ext z
    exact (h.link_iff hk z).trans ⟨fun ⟨m, e, l⟩ => ⟨m, l, e.symm⟩, fun ⟨m, l, e⟩ => ⟨m, e.symm, l⟩⟩
  constructor
  · rintro ⟨v, hv, h0, uniq, hc⟩
    obtain ⟨m, rfl, hm⟩ := (h.link_iff hk v).mp hv
    rw [hL m (hm.mem hk).1] at h0 hc
    exact ⟨m, hm, h0, fun w hw h1 => (cell_inj (hw.mem hk).1 (hm.mem hk).1
      (uniq _ ((h.link_iff hk _).mpr ⟨w, rfl, hw⟩) (by rwa [hL w (hw.mem hk).1]))).2.2,
      card.symm.trans hc⟩
  · rintro ⟨m, hm, h0, uniq, hc⟩
    refine ⟨cell j i m, (h.link_iff hk _).mpr ⟨m, rfl, hm⟩, by rwa [hL m (hm.mem hk).1],
      fun w hw h1 => ?_, (card.trans hc).trans (hL m (hm.mem hk).1).symm⟩
    obtain ⟨u, rfl, hu⟩ := (h.link_iff hk w).mp hw
    rw [uniq u hu (by rwa [← hL u (hu.mem hk).1])]

end Apart

/-! ### The board of a formula -/

/-- The kind of the tile in column `i` for the clause `c`, if there are `n` variables. -/
private def kind (n : ℕ) (c : List (Option Bool)) (i : ℕ) : Kind :=
  if i = 0 then .start else if i = n + 1 then .stop else .slot (c.getD (i - 1) none)

/-- The number of rows of tiles: the clauses are repeated often enough that the value of every
variable stays the same all along one of the repetitions. -/
private def depth (n : ℕ) (φ : List (List (Option Bool))) : ℕ := (n + 2) * φ.length

/-- The clause of the row `j` of tiles. -/
private def clauseAt (φ : List (List (Option Bool))) (j : ℕ) : List (Option Bool) :=
  φ.getD (j % φ.length) []

/-- The labels of the board. -/
private def mark (n : ℕ) (φ : List (List (Option Bool))) (x : Pt) : ℕ :=
  lab (kind n (clauseAt φ (x.1 / 10)) (x.2 / 10)) (12 * (x.1 % 10) + x.2 % 10 + 13)

private theorem mark_cell {n : ℕ} {φ : List (List (Option Bool))} {j i k : ℕ}
    (hk : inside.testBit k = true) :
    mark n φ (cell j i k) = lab (kind n (clauseAt φ j) i) k := by
  rw [inside_iff] at hk
  have h₁ : (cell j i k).1 / 10 = j := by simp only [cell]; omega
  have h₂ : (cell j i k).2 / 10 = i := by simp only [cell]; omega
  have h₃ : 12 * ((cell j i k).1 % 10) + (cell j i k).2 % 10 + 13 = k := by
    simp only [cell]; omega
  rw [mark, h₁, h₂, h₃]

/-! ### From a solved board to a satisfying assignment -/

/-- The cell `m` of the tile `t` is a `1`, or a `1` or a `2` lies beside it in the tile. -/
private def walled (t : Kind) (m : ℕ) : Bool :=
  lab t m == 1 || (near m).any fun y => inside.testBit y && (lab t y == 1 || lab t y == 2)

private theorem walled_left : ∀ t, t ≠ .start → ∀ r < 10, walled t (12 * r + 13) = true :=
  Kind.all (fun h => (h rfl).elim) (fun _ => by decide +kernel) (fun _ => by decide +kernel)
    (fun _ => by decide +kernel) (fun _ => by decide +kernel)

private theorem walled_top : ∀ t, ∀ c < 10, walled t (c + 13) = true :=
  Kind.all (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private theorem lab_corner : ∀ t, lab t 21 = 1 ∧ lab t 109 = 1 :=
  Kind.all (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cut_right : ∀ t, t ≠ .stop → [106] ∈ (cuts t).map Prod.fst :=
  Kind.all (fun _ => by decide) (fun h => (h rfl).elim) (fun _ => by decide) (fun _ => by decide)
    (fun _ => by decide)

private theorem cut_below : ∀ o,
    [128] ∈ (cuts (.slot o)).map Prod.fst ∧ [19, 127] ∈ (cuts (.slot o)).map Prod.fst
  | none | some false | some true => by decide

private theorem kind_ne_start {n : ℕ} {c : List (Option Bool)} {i : ℕ} (hi : i ≠ 0) :
    kind n c i ≠ .start := by
  rw [kind, ite_eq_right hi]
  split_ifs <;> simp

private theorem kind_slot {n : ℕ} {c : List (Option Bool)} {i : ℕ} (hi : i < n) :
    kind n c (i + 1) = .slot (c.getD i none) := by
  rw [kind, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]

/-- A `1` has no white neighbour. -/
private theorem Local.one {lab : ℕ → ℕ} {T : Set ℕ} (h : Local lab T) {k m : ℕ}
    (hk : inside.testBit k = true) (h1 : lab k = 1) (hm : Near k m) : m ∉ T := fun hT => by
  have hkT := h.num k hk (by omega)
  have hin := (inside_iff k).mp hk
  have ne : k ≠ m := by
    simp only [Near, near, List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  have := ((h.area k hkT).length_le (F := [k, m]) (by simp [ne])
    (by simpa using ⟨.refl, .single ⟨hm, hkT, hT⟩⟩) (u := k) (by simp) (by omega)).1
  simp [h1] at this

/-- Among more than `n` growing subsets of `n` elements, two consecutive ones agree. -/
private theorem exists_stable {n : ℕ} (A : ℕ → Finset ℕ) (hA : ∀ t ≤ n, A t ⊆ A (t + 1))
    (hn : ∀ t, A t ⊆ Finset.range n) : ∃ t ≤ n, A (t + 1) = A t := by
  by_contra h
  simp only [not_exists, not_and] at h
  have : ∀ t ≤ n + 1, t ≤ (A t).card := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      have := Finset.card_lt_card ((hA t (by omega)).ssubset_of_ne
        fun e => h t (by omega) e.symm)
      have := ih (by omega)
      omega
  have h₁ := this (n + 1) le_rfl
  have h₂ := Finset.card_le_card (hn (n + 1))
  rw [Finset.card_range] at h₂
  omega

private theorem exists_drop {P : ℕ → Prop} {n : ℕ} (h0 : P 0) (hn : ¬ P n) :
    ∃ i < n, P i ∧ ¬ P (i + 1) := by
  induction n with
  | zero => exact (hn h0).elim
  | succ n ih =>
    by_cases h : P n
    · exact ⟨n, by omega, h, hn⟩
    · obtain ⟨i, hi, hP⟩ := ih h
      exact ⟨i, by omega, hP⟩

section Sound

variable {n : ℕ} {φ : List (List (Option Bool))} {W B : Set Pt}
  (h : Rules (10 * depth n φ) (10 * (n + 2)) (mark n φ) W B) {j i : ℕ}

include h

private theorem Rules.white_num {k : ℕ} (hj : j < depth n φ) (hi : i < n + 2)
    (hk : inside.testBit k = true) (h0 : lab (kind n (clauseAt φ j) i) k ≠ 0) :
    cell j i k ∈ W := by
  refine h.num _ ?_ ?_ (by rwa [mark_cell hk]) <;> rw [inside_iff] at hk <;>
    simp only [cell] <;> omega

private theorem Rules.shut {m : ℕ} (hm : inside.testBit m = true)
    (hw : walled (kind n (clauseAt φ j) i) m = true) (hW : cell j i m ∈ W) {b : Pt}
    (hb : Side (cell j i m) b) (hout : ∀ y, inside.testBit y = true → cell j i y ≠ b) : b ∉ W := by
  intro hbW
  obtain ⟨hj, hi⟩ : j < depth n φ ∧ i < n + 2 := by
    have := h.sub _ hW
    simp only [cell] at this
    omega
  simp only [walled, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at hw
  have s : Link Side W (cell j i m) b := .single ⟨hb, hW, hbW⟩
  rcases hw with hw | ⟨y, hy, hy', hw⟩
  · have := ((h.area _ hW).length_le (F := [cell j i m, b]) (by simp [hout m hm])
      (by simpa using ⟨.refl, s⟩) (u := cell j i m) (by simp) (by rw [mark_cell hm]; omega)).1
    rw [mark_cell hm, hw] at this
    simp at this
  · have hyW := h.white_num hj hi hy' (by omega)
    have e : cell j i y ≠ cell j i m := fun e => by
      obtain rfl := (cell_inj hy' hm e).2.2
      rw [inside_iff] at hm
      simp only [near, List.mem_cons, List.not_mem_nil, or_false] at hy
      omega
    have l : Link Side W (cell j i m) (cell j i y) := .single ⟨side_near hm hy' hy, hW, hyW⟩
    have := ((h.area _ hW).length_le (F := [cell j i y, cell j i m, b])
      (by simp [hout m hm, hout y hy', e]) (by simpa using ⟨l, .refl, s⟩) (u := cell j i y)
      (by simp) (by rw [mark_cell hy']; omega)).1
    rw [mark_cell hy'] at this
    simp only [List.length_cons, List.length_nil] at this
    omega

private theorem Rules.apart : Apart W where
  right j i r hr hk hz := by
    have h₁ : inside.testBit (12 * r + 13) = true := (inside_iff _).mpr (by omega)
    refine h.shut h₁ (walled_left _ (kind_ne_start (by omega)) r hr) hz ?_ (fun y hy e => ?_) hk
    · simp only [Side, cell]
      omega
    · have := cell_inj hy ((inside_iff _).mpr (by omega)) e
      omega
  below j i c hc hk hz := by
    have h₁ : inside.testBit (c + 13) = true := (inside_iff _).mpr (by omega)
    refine h.shut h₁ (walled_top _ c hc) hz ?_ (fun y hy e => ?_) hk
    · simp only [Side, cell]
      omega
    · have := cell_inj hy ((inside_iff _).mpr (by omega)) e
      omega

private theorem Rules.tile (hj : j < depth n φ) (hi : i < n + 2) :
    Local (lab (kind n (clauseAt φ j) i)) (part W j i) where
  sub _ hk := hk.1
  num _ hk h0 := ⟨hk, h.white_num hj hi hk h0⟩
  area _ hk := (h.apart.numbered_iff hk fun _ => mark_cell).mp (h.area _ hk.2)
  pool k hk := by
    have hk := (corners_iff k).mp hk
    have := h.pool (cell j i k).1 (cell j i k).2 (by simp only [cell]; omega)
      (by simp only [cell]; omega)
    have e (m a b : ℕ) (hm : (1 ≤ m / 12 ∧ m / 12 ≤ 10) ∧ 1 ≤ m % 12 ∧ m % 12 ≤ 10)
        (h₁ : a = 10 * j + (m / 12 - 1)) (h₂ : b = 10 * i + (m % 12 - 1)) (hW : (a, b) ∈ W) :
        m ∈ part W j i := ⟨(inside_iff m).mpr hm, (Prod.ext h₁ h₂ : (a, b) = cell j i m) ▸ hW⟩
    simp only [cell] at this
    exact this.imp (e _ _ _ (by omega) (by omega) (by omega)) (Or.imp
      (e _ _ _ (by omega) (by omega) (by omega)) (Or.imp
        (e _ _ _ (by omega) (by omega) (by omega)) (e _ _ _ (by omega) (by omega) (by omega))))

/-- Between two tiles of a clause, one of the two cells of the wire is white. -/
private theorem Rules.gap (hj : j < depth n φ) (hi : i < n + 1) :
    94 ∈ part W j i ∨ 85 ∈ part W j (i + 1) := by
  have h₁ : 106 ∉ part W j i := fun hk => by
    refine (h.tile hj (by omega : i < n + 2)).cut (cut_right _ ?_) (by simpa using hk)
    rw [kind, ite_eq_right (by omega : i ≠ n + 1)]
    split_ifs <;> simp
  have h₂ : 97 ∉ part W j (i + 1) := (h.tile hj (by omega : i + 1 < n + 2)).one (k := 109)
    (by decide) (lab_corner _).2 (by decide)
  rcases h.pool (10 * j + 6) (10 * i + 9) (by omega) (by omega) with e | e | e | e
  · exact .inl ⟨by decide, e⟩
  · exact .inr ⟨by decide, by simpa [cell, Nat.mul_add] using e⟩
  · exact (h₁ ⟨by decide, e⟩).elim
  · exact (h₂ ⟨by decide, by simpa [cell, Nat.mul_add] using e⟩).elim

/-- Between two tiles of a variable, one of the two cells of the wire is white. -/
private theorem Rules.drop (hj : j + 1 < depth n φ) (hi : i < n) :
    127 ∈ part W j (i + 1) ∨ 19 ∈ part W (j + 1) (i + 1) := by
  have h₁ : 128 ∉ part W j (i + 1) := fun hk => by
    have t := h.tile (by omega : j < depth n φ) (by omega : i + 1 < n + 2)
    rw [kind_slot hi] at t
    exact t.cut (cut_below _).1 (by simpa using hk)
  have h₂ : 20 ∉ part W (j + 1) (i + 1) := (h.tile hj (by omega : i + 1 < n + 2)).one (k := 21)
    (by decide) (lab_corner _).1 (by decide)
  rcases h.pool (10 * j + 9) (10 * (i + 1) + 6) (by omega) (by omega) with e | e | e | e
  · exact .inl ⟨by decide, e⟩
  · exact (h₁ ⟨by decide, e⟩).elim
  · exact .inr ⟨by decide, by simpa [cell, Nat.mul_add] using e⟩
  · exact (h₂ ⟨by decide, by simpa [cell, Nat.mul_add] using e⟩).elim

private theorem Rules.rise (hi : i < n) {j' : ℕ} (hj : j ≤ j') (hj' : j' < depth n φ)
    (hx : 19 ∈ part W j (i + 1)) : 19 ∈ part W j' (i + 1) := by
  induction j', hj using Nat.le_induction with
  | base => exact hx
  | succ j' _ ih =>
    refine (h.drop hj' hi).resolve_left fun hb => ?_
    have t := h.tile (by omega : j' < depth n φ) (by omega : i + 1 < n + 2)
    rw [kind_slot hi] at t
    exact t.cut (cut_below _).2 (by simpa using ⟨ih (by omega), hb⟩)

/-- A clause whose variables keep their values down to the next row of tiles is satisfied. -/
private theorem Rules.clause (hj : j + 1 < depth n φ)
    (keep : ∀ i < n, 19 ∈ part W (j + 1) (i + 1) → 19 ∈ part W j (i + 1)) :
    ∃ i < n, ∃ b, (clauseAt φ j).getD i none = some b ∧ (b = true ↔ 19 ∈ part W j (i + 1)) := by
  have hj' : j < depth n φ := by omega
  obtain ⟨i, hi, hu, hu'⟩ := exists_drop (P := fun i => 85 ∈ part W j (i + 1)) (n := n)
    ((h.gap hj' (by omega)).resolve_left fun hb => (h.tile hj' (by omega : 0 < n + 2)).cut
      (w := [94]) (by simp [kind, cuts]) (by simpa using hb))
    (fun hb => (h.tile hj' (by omega : n + 1 < n + 2)).cut (w := [85]) (by simp [kind, cuts])
      (by simpa using hb))
  have hr := (h.gap hj' (by omega : i + 1 < n + 1)).resolve_right hu'
  have t := h.tile hj' (by omega : i + 1 < n + 2)
  rw [kind_slot hi] at t
  have hx : 19 ∉ part W j (i + 1) → 127 ∈ part W j (i + 1) := fun hx =>
    (h.drop hj hi).resolve_right fun hb => hx (keep i hi hb)
  refine ⟨i, hi, ?_⟩
  match hs : (clauseAt φ j).getD i none with
  | none =>
    rw [hs] at t
    by_cases hx' : 19 ∈ part W j (i + 1)
    · exact (t.cut (w := [85, 94, 19]) (by decide) (by simpa using ⟨hu, hr, hx'⟩)).elim
    · exact (t.cut (w := [85, 94, 127]) (by decide) (by simpa using ⟨hu, hr, hx hx'⟩)).elim
  | some false =>
    rw [hs] at t
    refine ⟨false, rfl, by simp, fun hx' => ?_⟩
    exact (t.cut (w := [85, 94, 19]) (by decide) (by simpa using ⟨hu, hr, hx'⟩)).elim
  | some true =>
    rw [hs] at t
    refine ⟨true, rfl, fun _ => ?_, fun _ => rfl⟩
    by_contra hx'
    exact t.cut (w := [85, 94, 127]) (by decide) (by simpa using ⟨hu, hr, hx hx'⟩)

private theorem Rules.sat (hφ : φ ≠ []) : ∃ a, DenseSAT.cnfSat φ a := by
  classical
  have hm : 0 < φ.length := List.length_pos_iff.mpr hφ
  have up {t j j' i : ℕ} (ht : t ≤ n) (h₁ : j ≤ j') (h₂ : j' ≤ (t + 1) * φ.length) (hi : i < n) :=
    h.rise hi h₁ (lt_of_le_of_lt h₂ (Nat.mul_lt_mul_of_pos_right (by omega : t + 1 < n + 2) hm))
  let A (t : ℕ) := (Finset.range n).filter fun i => 19 ∈ part W (t * φ.length) (i + 1)
  have mem {t i : ℕ} : i ∈ A t ↔ i < n ∧ 19 ∈ part W (t * φ.length) (i + 1) := by simp [A]
  obtain ⟨t, ht, e⟩ := exists_stable A (fun t ht i hi => mem.mpr ⟨(mem.mp hi).1,
      up ht (Nat.mul_le_mul_right _ (by omega)) le_rfl (mem.mp hi).1 (mem.mp hi).2⟩)
    (fun t => Finset.filter_subset _ _)
  have back {j i : ℕ} (hi : i < n) (h₁ : t * φ.length ≤ j) (h₂ : j ≤ (t + 1) * φ.length) :
      19 ∈ part W j (i + 1) ↔ i ∈ A t :=
    ⟨fun hx => e ▸ mem.mpr ⟨hi, up ht h₂ le_rfl hi hx⟩, fun hx => up ht h₁ h₂ hi (mem.mp hx).2⟩
  refine ⟨(List.range n).map fun i => decide (i ∈ A t), fun c hc => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  have top : t * φ.length + j + 1 ≤ (t + 1) * φ.length := by
    rw [Nat.succ_mul]
    omega
  obtain ⟨i, hi, b, hb, hv⟩ := h.clause
    (lt_of_le_of_lt top (Nat.mul_lt_mul_of_pos_right (by omega : t + 1 < n + 2) hm))
    (fun i hi hx => (back hi (by omega) (by omega)).mpr ((back hi (by omega) top).mp hx))
  rw [back hi (by omega) (by omega)] at hv
  rw [clauseAt, Nat.mul_add_mod_of_lt hj, List.getD_eq_getElem _ _ hj,
    List.getD_eq_getElem?_getD] at hb
  refine ⟨i, b, ?_, ?_⟩
  · cases hc : φ[j][i]? with
    | none => simp [hc] at hb
    | some o => simpa [hc] using hb
  · simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq]
    exact Bool.eq_iff_iff.mpr (by simpa using hv.symm)

end Sound

/-! ### From a satisfying assignment to a solved board -/

section Fill

variable (n : ℕ) (a : List Bool) (φ : List (List (Option Bool)))

/-- The value that the assignment `a` gives the variable of the column `i` of tiles. -/
private def value (i : ℕ) : Bool := if i = 0 ∨ i = n + 1 then true else a.getD (i - 1) false

/-- Whether the clause `c` has a true literal before the column `i` of tiles. -/
private def met (c : List (Option Bool)) : ℕ → Bool
  | 0 => false
  | i + 1 => next (kind n c i) (value n a i) (met c i)

/-- The white cells of the tile in row `j` and column `i` of tiles. -/
private def pic (j i : ℕ) : ℕ :=
  white (kind n (clauseAt φ j) i) (value n a i) (met n a (clauseAt φ j) i)

/-- The filling of the board for the assignment `a`. -/
private def paint (r c : ℕ) : Bool :=
  !(pic n a φ (r / 10) (c / 10)).testBit (12 * (r % 10) + c % 10 + 13)

variable {n a φ}

private theorem next_true (t : Kind) (x : Bool) : next t x true = true := by
  unfold next
  split <;> simp

private theorem met_last {c : List (Option Bool)} (hc : DenseSAT.clauseSat c a)
    (hn : c.length ≤ n) : met n a c (n + 1) = true := by
  obtain ⟨i, b, h₁, h₂⟩ := hc
  have hi : i < n := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h₁).1 hn
  suffices ∀ d, i + 2 + d ≤ n + 1 → met n a c (i + 2 + d) = true by
    have := this (n - i - 1) (by omega)
    rwa [show i + 2 + (n - i - 1) = n + 1 by omega] at this
  intro d
  induction d with
  | zero =>
    intro _
    have e₁ : kind n c (i + 1) = .slot (some b) := by
      rw [kind_slot hi, List.getD_eq_getElem?_getD, h₁, Option.getD_some]
    have e₂ : value n a (i + 1) = b := by
      rw [value, ite_eq_right (by omega), Nat.add_sub_cancel, List.getD_eq_getElem?_getD, h₂,
        Option.getD_some]
    change next (kind n c (i + 1)) (value n a (i + 1)) (met n a c (i + 1)) = true
    simp [e₁, e₂, next]
  | succ d ih =>
    intro hd
    change next _ _ (met n a c (i + 2 + d)) = true
    rw [ih (by omega), next_true]

variable (hφ : ∀ c ∈ φ, DenseSAT.clauseSat c a ∧ c.length ≤ n)

local notation "Wh" => shade (10 * depth n φ) (10 * (n + 2)) (paint n a φ) false
local notation "Bl" => shade (10 * depth n φ) (10 * (n + 2)) (paint n a φ) true

private theorem mem_paint {b : Bool} {j i k : ℕ} (hk : inside.testBit k = true) :
    cell j i k ∈ shade (10 * depth n φ) (10 * (n + 2)) (paint n a φ) b ↔
      (j < depth n φ ∧ i < n + 2) ∧ (pic n a φ j i).testBit k = !b := by
  rw [inside_iff] at hk
  have h₁ : (cell j i k).1 / 10 = j := by simp only [cell]; omega
  have h₂ : (cell j i k).2 / 10 = i := by simp only [cell]; omega
  have h₃ : 12 * ((cell j i k).1 % 10) + (cell j i k).2 % 10 + 13 = k := by
    simp only [cell]; omega
  simp only [shade, Set.mem_ofPred_eq, paint, h₁, h₂, h₃, ← and_assoc]
  refine and_congr ?_ (by cases (pic n a φ j i).testBit k <;> cases b <;> simp)
  simp only [cell]
  omega

include hφ

private theorem fits_pic {j i : ℕ} (hj : j < depth n φ) (hi : i < n + 2) :
    Fits (kind n (clauseAt φ j) i) (value n a i) (met n a (clauseAt φ j) i) (pic n a φ j i) := by
  refine fits_spec ?_
  have hm : j % φ.length < φ.length := Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
    simp [depth, h] at hj)
  obtain ⟨h₁, h₂⟩ := hφ _ (List.getElem_mem hm)
  rw [clauseAt, List.getD_eq_getElem _ _ hm]
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · simp [kind, legal, value, met]
  by_cases e : i = n + 1
  · subst e
    simp [kind, legal, value, met_last h₁ h₂]
  · simp [kind, legal, h0.ne', e]

private theorem paint_apart : Apart Wh where
  right j i r hr hk hz := by
    obtain ⟨⟨hj, hi⟩, h₁⟩ := (mem_paint ((inside_iff _).mpr (by omega))).mp hk
    obtain ⟨⟨_, hi'⟩, h₂⟩ := (mem_paint ((inside_iff _).mpr (by omega))).mp hz
    rw [(fits_pic hφ hj hi).right r hr] at h₁
    rw [(fits_pic hφ hj hi').left r hr] at h₂
    simp only [Bool.not_false, Bool.and_eq_true, beq_iff_eq] at h₁
    simp [h₁.1, met, h₁.2] at h₂
  below j i c hc hk hz := by
    obtain ⟨⟨hj, hi⟩, h₁⟩ := (mem_paint ((inside_iff _).mpr (by omega))).mp hk
    obtain ⟨⟨hj', _⟩, h₂⟩ := (mem_paint ((inside_iff _).mpr (by omega))).mp hz
    rw [(fits_pic hφ hj hi).bottom c hc] at h₁
    rw [(fits_pic hφ hj' hi).top c hc] at h₂
    simp only [Bool.not_false, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h₁
    simp [h₁.1, h₁.2] at h₂

private theorem paint_area (x : Pt) (hx : x ∈ Wh) : Numbered Side (mark n φ) Wh x := by
  obtain ⟨j, i, k, hk, rfl⟩ := exists_cell x
  obtain ⟨⟨hj, hi⟩, hw⟩ := (mem_paint hk).mp hx
  have f := fits_pic hφ hj hi
  have e : part Wh j i = {m | (pic n a φ j i).testBit m = true} := Set.ext fun m =>
    ⟨fun hm => by simpa using ((mem_paint hm.1).mp hm.2).2,
      fun hm => ⟨f.sub m hm, (mem_paint (f.sub m hm)).mpr ⟨⟨hj, hi⟩, hm⟩⟩⟩
  refine ((paint_apart hφ).numbered_iff ⟨hk, hx⟩ fun _ => mark_cell).mpr ?_
  rw [e]
  exact f.area k hw

/-- In every even row, one of the two cells beside the border between two tiles of a clause is
white. -/
private theorem paint_right {j i r : ℕ} (hj : j < depth n φ) (hi : i < n + 1) (hr : r < 10)
    (h2 : r % 2 = 0) : cell j i (12 * r + 22) ∈ Wh ∨ cell j (i + 1) (12 * r + 13) ∈ Wh := by
  rw [mem_paint ((inside_iff _).mpr (by omega)), mem_paint ((inside_iff _).mpr (by omega)),
    (fits_pic hφ hj (by omega)).right r hr, (fits_pic hφ hj (by omega)).left r hr]
  change _ ∨ _ ∧ (if r = 6 then !next _ _ _ else _) = _
  by_cases e : r = 6
  · simp only [e]
    cases next (kind n (clauseAt φ j) i) (value n a i) (met n a (clauseAt φ j) i) <;>
      simp [hj] <;> omega
  · exact .inr ⟨⟨hj, by omega⟩, by simp [e, h2]⟩

/-- In every even column, one of the two cells beside the border between two rows of tiles is
white. -/
private theorem paint_below {j i c : ℕ} (hj : j + 1 < depth n φ) (hi : i < n + 2) (hc : c < 10)
    (h2 : c % 2 = 0) : cell j i (c + 121) ∈ Wh ∨ cell (j + 1) i (c + 13) ∈ Wh := by
  rw [mem_paint ((inside_iff _).mpr (by omega)), mem_paint ((inside_iff _).mpr (by omega)),
    (fits_pic hφ (by omega) hi).bottom c hc, (fits_pic hφ hj hi).top c hc]
  by_cases e : c = 6
  · simp only [e]
    cases value n a i <;> simp [hj, hi]
    omega
  · exact .inr ⟨⟨hj, hi⟩, by simp [e, h2]⟩

private theorem paint_pool (r c : ℕ) (hr : r + 1 < 10 * depth n φ) (hc : c + 1 < 10 * (n + 2)) :
    (r, c) ∈ Wh ∨ (r, c + 1) ∈ Wh ∨ (r + 1, c) ∈ Wh ∨ (r + 1, c + 1) ∈ Wh := by
  have cast {x y j i k : ℕ} (hW : cell j i k ∈ Wh) (h₁ : x = 10 * j + (k / 12 - 1))
      (h₂ : y = 10 * i + (k % 12 - 1)) : (x, y) ∈ Wh :=
    (Prod.ext h₁ h₂ : (x, y) = cell j i k) ▸ hW
  by_cases e₁ : c % 10 = 9
  · obtain ⟨e, he, h2⟩ : ∃ e, (e = r ∨ e = r + 1) ∧ e % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one r with h | h
      exacts [⟨r, .inl rfl, h⟩, ⟨r + 1, .inr rfl, by omega⟩]
    have h := (paint_right hφ (by omega : e / 10 < depth n φ) (by omega : c / 10 < n + 1)
      (by omega : e % 10 < 10) (by omega)).imp (cast (x := e) (y := c) · (by omega) (by omega))
        (cast (x := e) (y := c + 1) · (by omega) (by omega))
    rcases he with rfl | rfl
    exacts [h.elim .inl fun h => .inr (.inl h), .inr (.inr h)]
  by_cases e₂ : r % 10 = 9
  · obtain ⟨e, he, h2⟩ : ∃ e, (e = c ∨ e = c + 1) ∧ e % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one c with h | h
      exacts [⟨c, .inl rfl, h⟩, ⟨c + 1, .inr rfl, by omega⟩]
    have h := (paint_below hφ (by omega : r / 10 + 1 < depth n φ) (by omega : e / 10 < n + 2)
      (by omega : e % 10 < 10) (by omega)).imp (cast (x := r) (y := e) · (by omega) (by omega))
        (cast (x := r + 1) (y := e) · (by omega) (by omega))
    rcases he with rfl | rfl
    exacts [h.elim .inl fun h => .inr (.inr (.inl h)),
      h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inr h))]
  · have hj : r / 10 < depth n φ := by omega
    have hi : c / 10 < n + 2 := by omega
    have f := fits_pic hφ hj hi
    have w {k : ℕ} (h : (pic n a φ (r / 10) (c / 10)).testBit k = true) :
        cell (r / 10) (c / 10) k ∈ Wh := (mem_paint (f.sub _ h)).mpr ⟨⟨hj, hi⟩, h⟩
    exact (f.pool (12 * (r % 10) + c % 10 + 13) ((corners_iff _).mpr (by omega))).imp
      (fun h => cast (w h) (by omega) (by omega)) (Or.imp
        (fun h => cast (w h) (by omega) (by omega)) (Or.imp
          (fun h => cast (w h) (by omega) (by omega)) fun h => cast (w h) (by omega) (by omega)))

/-- A cell linked to all exits of a tile is linked to all its black cells. -/
private theorem paint_flood {j i : ℕ} (hj : j < depth n φ) (hi : i < n + 2) {x : Pt}
    (h : ∀ k ∈ exits (kind n (clauseAt φ j) i), Link Side Bl x (cell j i k)) {k : ℕ}
    (hk : inside.testBit k = true) (hB : cell j i k ∈ Bl) : Link Side Bl x (cell j i k) := by
  have f := fits_pic hφ hj hi
  have he : ∀ t, (∀ k ∈ exits t, inside.testBit k = true) ∧ (exits t).Nodup :=
    Kind.all (by decide) (by decide) (by decide) (by decide) (by decide)
  let S : Set ℕ := {m | inside.testBit m = true ∧ (pic n a φ j i).testBit m = false}
  have mem {m : ℕ} (hm : m ∈ S) : cell j i m ∈ Bl :=
    (mem_paint hm.1).mpr ⟨⟨hj, hi⟩, by simpa using hm.2⟩
  refine ((region_spec (W := inside ^^^ pic n a φ j i) (S := S)
    (Q := fun k => Link Side Bl x (cell j i k)) (fun m hm => ?_) (fun m hm => hm.1)
    (fun m hm l m' hm' e => l.tail ⟨side_near hm.1 hm'.1 e, mem hm, mem hm'⟩) 80 _ _ (he _).2
    (fun m hm => ⟨⟨(he _).1 m hm, f.shore m hm⟩, h m hm⟩) (List.Subset.refl _)).2.2 k
    (f.sea k hk (by simpa using ((mem_paint hk).mp hB).2))).2
  have := f.sub m
  rw [Nat.testBit_xor] at hm
  cases h₁ : inside.testBit m <;> cases h₂ : (pic n a φ j i).testBit m <;> simp_all [S]

private theorem paint_sea (x : Pt) (hx : x ∈ Bl) (y : Pt) (hy : y ∈ Bl) : Link Side Bl x y := by
  have black {j i k : ℕ} (hj : j < depth n φ) (hi : i < n + 2) (hk : inside.testBit k = true)
      (hw : (pic n a φ j i).testBit k = false) : cell j i k ∈ Bl :=
    (mem_paint hk).mpr ⟨⟨hj, hi⟩, by simpa using hw⟩
  have stop (j : ℕ) : kind n (clauseAt φ j) (n + 1) = .stop := by simp [kind]
  let hub (j : ℕ) := cell j (n + 1) 130
  have hub_mem {j : ℕ} (hj : j < depth n φ) : hub j ∈ Bl :=
    black hj (by omega) (by decide) ((fits_pic hφ hj (by omega)).shore 130 (by simp [stop, exits]))
  have col (j : ℕ) (hj : j < depth n φ) : Link Side Bl (hub 0) (hub j) := by
    induction j with
    | zero => exact .refl
    | succ j ih =>
      have h₁ : cell (j + 1) (n + 1) 22 ∈ Bl := black hj (by omega) (by decide)
        (by simpa using (fits_pic hφ hj (by omega : n + 1 < n + 2)).top 9 (by omega))
      have h₂ := paint_flood hφ hj (by omega : n + 1 < n + 2) (x := hub (j + 1))
        (by simp [stop, exits, hub, Relation.ReflTransGen.refl]) (by decide) h₁
      have h₃ : Side (cell j (n + 1) 130) (cell (j + 1) (n + 1) 22) := by
        unfold Side cell
        omega
      exact ((ih (by omega)).tail ⟨h₃, hub_mem (by omega), h₁⟩).trans h₂.symm
  have row {j : ℕ} (hj : j < depth n φ) (d i : ℕ) (hd : i + d = n + 1) {k : ℕ}
      (hk : inside.testBit k = true) (hB : cell j i k ∈ Bl) :
      Link Side Bl (hub 0) (cell j i k) := by
    induction d generalizing i k with
    | zero =>
      obtain rfl : i = n + 1 := by omega
      exact (col j hj).trans (paint_flood hφ hj (by omega)
        (by simp [stop, exits, hub, Relation.ReflTransGen.refl]) hk hB)
    | succ d ih =>
      refine paint_flood hφ hj (by omega) (fun m hm => ?_) hk hB
      obtain ⟨r, hr, h2, rfl⟩ : ∃ r < 10, r % 2 = 1 ∧ m = 12 * r + 22 := by
        rw [show exits (kind n (clauseAt φ j) i) = [34, 58, 82, 106, 130] by
          unfold kind; split_ifs <;> first | omega | rfl] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl
        exacts [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩]
      have i₁ : inside.testBit (12 * r + 13) = true := (inside_iff _).mpr (by omega)
      have h₁ : cell j (i + 1) (12 * r + 13) ∈ Bl := black hj (by omega) i₁
        (by rw [(fits_pic hφ hj (by omega)).left r hr, ite_eq_right (by omega)]; simp [h2])
      have h₂ : cell j i (12 * r + 22) ∈ Bl := black hj (by omega) ((inside_iff _).mpr (by omega))
        (by rw [(fits_pic hφ hj (by omega)).right r hr]; simp; omega)
      refine (ih (i + 1) (by omega) i₁ h₁).tail ⟨?_, h₁, h₂⟩
      simp only [Side, cell]
      omega
  have all (z : Pt) (hz : z ∈ Bl) : Link Side Bl (hub 0) z := by
    obtain ⟨j, i, k, hk, rfl⟩ := exists_cell z
    obtain ⟨⟨hj, hi⟩, -⟩ := (mem_paint hk).mp hz
    exact row hj (n + 1 - i) i (by omega) hk hz
  exact (all x hx).symm.trans (all y hy)

private theorem rules_paint : Rules (10 * depth n φ) (10 * (n + 2)) (mark n φ) Wh Bl where
  sub _ hx := ⟨hx.1, hx.2.1⟩
  num x hr hc h0 := by
    obtain ⟨j, i, k, hk, rfl⟩ := exists_cell x
    have hin := (inside_iff k).mp hk
    have hji : j < depth n φ ∧ i < n + 2 := by
      simp only [cell] at hr hc
      omega
    rw [mark_cell hk] at h0
    exact (mem_paint hk).mpr ⟨hji, by simpa using (fits_pic hφ hji.1 hji.2).num k hk h0⟩
  area := paint_area hφ
  sea := paint_sea hφ
  pool := paint_pool hφ

end Fill

/-- The board of a formula is solvable exactly when the formula is satisfiable. -/
private theorem feasible_iff {n : ℕ} {φ : List (List (Option Bool))} (hφ : φ ≠ [])
    (hn : ∀ c ∈ φ, c.length ≤ n) :
    NurikabeFeasible (board (10 * depth n φ) (10 * (n + 2)) (mark n φ)) ↔
      ∃ a, DenseSAT.cnfSat φ a := by
  have pos : 0 < 10 * depth n φ :=
    Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (List.length_pos_iff.mpr hφ))
  constructor
  · rintro ⟨p, hp⟩
    exact ((solves_board_iff pos).mp hp).sat hφ
  · rintro ⟨a, ha⟩
    exact ⟨paint n a φ, (solves_board_iff pos).mpr (rules_paint fun c hc => ⟨ha c hc, hn c hc⟩)⟩

/-! ### The reduction in polynomial time -/

section Emit

open MetaMathlibExt BitstringEncoding ComplexityTheory
open PolynomialEncoding PolynomialEncoding.FrameLoop PolynomialEncoding.StreamScan
open DenseSAT (decodeCNF decodeAux denseSatDec)
open DenseSAT.Converter (bitEncode_eq_flatMap delimit_eq)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)
open DominatingSetPartialGrid.PadDense (decodeCNF_clause_length_le)

private theorem flatMap_range_mul {β : Type} (a k : ℕ) (f : ℕ → List β) :
    (List.range (a * k)).flatMap f =
      (List.range k).flatMap fun q => (List.range a).flatMap fun r => f (a * q + r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, List.range_add, List.flatMap_append, ih, List.range_succ,
      List.flatMap_append, List.flatMap_map]
    simp

/-- The row `r` of a tile, as part of an encoded row of the board. -/
private def seg (t : Kind) (r : ℕ) : List Bool :=
  (List.range 10).flatMap fun k => delimit (bitEncode (lab t (12 * r + k + 13)))

/-- The row `r` of the tiles of a clause. -/
private def line (n : ℕ) (c : List (Option Bool)) (r : ℕ) : List Bool :=
  seg .start r ++ (List.range n).flatMap (fun i => seg (.slot (c.getD i none)) r) ++ seg .stop r

private theorem encode_board (n : ℕ) (φ : List (List (Option Bool))) :
    bitEncode (board (10 * depth n φ) (10 * (n + 2)) (mark n φ)) = (List.range (n + 2)).flatMap
      fun _ => (List.range φ.length).flatMap fun j => (List.range 10).flatMap fun r =>
        delimit (line n (φ.getD j []) r) := by
  rw [bitEncode_eq_flatMap, board, List.flatMap_map, flatMap_range_mul, depth, Nat.mul_comm (n + 2),
    flatMap_range_mul]
  refine List.flatMap_congr fun t _ => List.flatMap_congr fun j hj => List.flatMap_congr
    fun r hr => congrArg delimit ?_
  have hr := List.mem_range.mp hr
  have hj : (φ.length * t + j) % φ.length = j := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (List.mem_range.mp hj)]
  generalize φ.length * t + j = J at hj ⊢
  rw [bitEncode_eq_flatMap, List.flatMap_map, flatMap_range_mul]
  have e (i : ℕ) : ((List.range 10).flatMap fun k =>
      delimit (bitEncode (mark n φ (10 * J + r, 10 * i + k)))) = seg (kind n (φ.getD j []) i) r :=
    List.flatMap_congr fun k hk => by
      have hk := List.mem_range.mp hk
      rw [mark, show (10 * J + r) / 10 = J by omega, show (10 * i + k) / 10 = i by omega,
        show (10 * J + r) % 10 = r by omega, show (10 * i + k) % 10 = k by omega, clauseAt, hj]
  rw [List.flatMap_congr fun i _ => e i, List.range_succ, List.flatMap_append,
    List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_singleton, line,
    List.flatMap_congr fun i hi => by rw [Nat.succ_eq_add_one, kind_slot (List.mem_range.mp hi)]]
  simp [kind]

/- A dense formula is read two bits at a time. Its clauses are framed, with two bits per slot. -/

private def slotBits (o : Option Bool) : List Bool := [o.isSome, o.getD false]

/-- The words `out a b` for the pairs `a, b` of successive bits. -/
private def pairs (out : Bool → Bool → List Bool) : List Bool → List Bool :=
  scan (fun q b => q.elim (some b, []) fun a => (none, out a b)) (fun _ => []) none

private theorem poly_pairs (out : Bool → Bool → List Bool) : IsPolyTime (pairs out) :=
  polyScan _ _ _

private theorem pairs_cons (out : Bool → Bool → List Bool) (a b : Bool) (w : List Bool) :
    pairs out (a :: b :: w) = out a b ++ pairs out w := rfl

private def tokens : List Bool → List Bool := pairs fun a b =>
  if a then [true, true, true, !b] else if b then [true, false, true, false] else [false]

private theorem poly_tokens : IsPolyTime tokens := poly_pairs _

private theorem tokens_eq (w : List Bool) (cur : List (Option Bool)) : ∃ rest,
    (cur.reverse.flatMap slotBits).flatMap (fun b => [true, b]) ++ tokens w =
      ((decodeAux w cur).flatMap fun c => delimit (c.flatMap slotBits)) ++ rest := by
  induction w, cur using decodeAux.induct with
  | case1 r cur ih =>
    obtain ⟨rest, h⟩ := ih
    refine ⟨rest, ?_⟩
    rw [decodeAux, List.flatMap_cons, List.append_assoc, ← h, delimit_eq]
    simp [tokens, pairs_cons]
  | case2 r cur ih | case3 s r cur ih =>
    obtain ⟨rest, h⟩ := ih
    refine ⟨rest, ?_⟩
    rw [decodeAux, ← h]
    simp [tokens, pairs_cons, slotBits]
  | case4 w cur h₁ h₂ h₃ => exact ⟨_, by rw [decodeAux.eq_4 _ _ h₁ h₂ h₃]; rfl⟩

private theorem count_eq (w : List Bool) (cur : List (Option Bool)) :
    pairs (fun a b => if a || b then [] else [false]) w =
      List.replicate (decodeAux w cur).length false := by
  induction w, cur using decodeAux.induct with
  | case1 r cur ih => simpa [pairs_cons, decodeAux, List.replicate_succ] using ih
  | case2 r cur ih | case3 s r cur ih => simpa [pairs_cons, decodeAux] using ih
  | case4 w cur h₁ h₂ h₃ =>
    rw [decodeAux.eq_4 _ _ h₁ h₂ h₃]
    match w with
    | [] | [_] => rfl
    | false :: false :: r => exact (h₁ r rfl).elim
    | false :: true :: r => exact (h₂ r rfl).elim
    | true :: s :: r => exact (h₃ s r rfl).elim

private theorem skip_frames {β : Type} (g : β → List Bool) (l : List β) (rest : List Bool) :
    afterFrame^[l.length] ((l.flatMap fun c => delimit (g c)) ++ rest) = rest := by
  induction l with
  | nil => rfl
  | cons c l ih => simpa [List.append_assoc] using ih

private theorem slot_nth (c : List (Option Bool)) (i : ℕ) :
    ((c.flatMap slotBits).drop (2 * i)).headD false = (c.getD i none).isSome ∧
      ((c.flatMap slotBits).drop (2 * i + 1)).headD false = (c.getD i none).getD false := by
  induction c generalizing i with
  | nil => simp
  | cons o c ih =>
    cases i with
    | zero => simp [slotBits]
    | succ i =>
      simpa [slotBits, Nat.mul_succ, List.getD_cons_succ, -List.getD_eq_getElem?_getD] using ih i

/-- The row `r` of the tile for the slot `i` of a clause. The input is the number of the clause in
unary, framed, followed by the formula. -/
private def pick (r : ℕ) (y : List Bool) (i : ℕ) : List Bool :=
  let c := firstFrame (afterFrame^[(firstFrame y).length] (tokens (afterFrame y)))
  if (c.drop (2 * i)).headD false then
    if (c.drop (2 * i + 1)).headD false then seg (.slot (some true)) r
    else seg (.slot (some false)) r
  else seg (.slot none) r

/-- The ten encoded rows of the board for a clause, with the same input. -/
private def rowsBits (y : List Bool) : List Bool :=
  (List.range 10).flatMap fun r =>
    delimit (seg .start r ++ (List.range (afterFrame y).length).flatMap (pick r y) ++ seg .stop r)

private theorem rowsBits_eq {w : List Bool} {j : ℕ} (hj : j < (decodeCNF w).length) :
    rowsBits (delimit (List.replicate j false) ++ w) =
      (List.range 10).flatMap fun r => delimit (line w.length ((decodeCNF w).getD j []) r) := by
  obtain ⟨rest, h⟩ := tokens_eq w []
  have h : afterFrame^[j] (tokens w) = delimit ((decodeCNF w)[j].flatMap slotBits) ++
      (((decodeCNF w).drop (j + 1)).flatMap (fun c => delimit (c.flatMap slotBits)) ++ rest) := by
    have := skip_frames (List.flatMap slotBits) ((decodeCNF w).take j)
      (((decodeCNF w).drop j).flatMap (fun c => delimit (c.flatMap slotBits)) ++ rest)
    rw [← List.append_assoc, ← List.flatMap_append, List.take_append_drop,
      List.length_take_of_le hj.le, ← List.getElem_cons_drop hj, List.flatMap_cons,
      List.append_assoc] at this
    exact (congrArg _ h).trans this
  refine List.flatMap_congr fun r _ => ?_
  rw [afterFrame_delimit, line, List.flatMap_congr fun i _ => ?_]
  rw [pick, firstFrame_delimit, afterFrame_delimit, List.length_replicate, h, firstFrame_delimit,
    List.getD_eq_getElem _ _ hj]
  obtain ⟨h₁, h₂⟩ := slot_nth (decodeCNF w)[j] i
  rw [h₁, h₂]
  rcases (decodeCNF w)[j].getD i none with _ | _ | _ <;> rfl

private theorem poly_pick (r : ℕ) :
    IsPolyTime fun s => pick r (afterFrame s) (firstFrame s).length := by
  have hy := polyAfterFrame
  have hc := (polyCountIterate polyAfterFrame length_afterFrame_le
    (PolyCount.length (hy.comp polyFirstFrame))
    ((hy.comp polyAfterFrame).comp poly_tokens)).comp polyFirstFrame
  have hi := PolyCount.length polyFirstFrame
  have bit (n : List Bool → ℕ) (hn : PolyCount n) := polyHead
    (polyCountIterate polyTail (fun _ => by simp) hn hc)
  simp only [List.tail_iterate] at bit
  have h := polyIte (bit _ (hi.add hi))
    (polyIte (bit _ ((hi.add hi).add (PolyCount.const 1))) (polyConst (seg (.slot (some true)) r))
      (polyConst (seg (.slot (some false)) r))) (polyConst (seg (.slot none) r))
  simpa only [pick, two_mul, Function.comp_apply] using h

private theorem poly_flatMap (l : List ℕ) {F : ℕ → List Bool → List Bool}
    (hF : ∀ r, IsPolyTime (F r)) : IsPolyTime fun y => l.flatMap fun r => F r y := by
  induction l with
  | nil => exact polyConst []
  | cons r l ih => exact polyAppend (hF r) ih

private theorem poly_rowsBits : IsPolyTime rowsBits :=
  poly_flatMap _ fun r => (polyAppend (polyAppend (polyConst _)
    (polyFlatMapRange (PolyCount.length polyAfterFrame) (poly_pick r))) (polyConst _)).comp
      polyDelimit

private theorem poly_count : PolyCount fun w => (decodeCNF w).length := by
  have h := poly_pairs fun a b => if a || b then [] else [false]
  rwa [funext fun w => count_eq w []] at h

/-- The reduction. The empty formula goes to a board of one cell without a number. -/
private def reduce (w : List Bool) : List Bool :=
  if decide ((decodeCNF w).length = 0) then bitEncode (board 1 1 fun _ => 0)
  else (List.range (w.length + 2)).flatMap fun _ => (List.range (decodeCNF w).length).flatMap
    fun j => rowsBits (delimit (List.replicate j false) ++ w)

private theorem poly_reduce : IsPolyTime reduce := by
  have h := polyFlatMapRange (f := fun w j => rowsBits (delimit (List.replicate j false) ++ w))
    poly_count ((polyPack (PolyCount.length polyFirstFrame) polyAfterFrame).comp poly_rowsBits)
  exact polyIte (poly_count.eq (PolyCount.const 0)) (polyConst _)
    (polyFlatMapRange ((PolyCount.length (polyDecode polyEncode)).add (PolyCount.const 2))
      (polyAfterFrame.comp h))

private theorem reduce_eq {w : List Bool} (h0 : decodeCNF w ≠ []) : reduce w = bitEncode
    (board (10 * depth w.length (decodeCNF w)) (10 * (w.length + 2))
      (mark w.length (decodeCNF w))) := by
  simp only [reduce, encode_board, List.length_eq_zero_iff, h0, decide_false, Bool.false_eq_true,
    ite_false]
  exact List.flatMap_congr fun _ _ => List.flatMap_congr fun j hj =>
    rowsBits_eq (List.mem_range.mp hj)

private theorem denseSatDec_polyManyOneRed_nurikabe : PolyManyOneRed denseSatDec nurikabeDec := by
  classical
  refine ⟨reduce, poly_reduce, fun w => ?_⟩
  rw [denseSatDec]
  by_cases h0 : decodeCNF w = []
  · have hs : DenseSAT.SAT w := ⟨[], by simp [DenseSAT.cnfSat, h0]⟩
    have hf : NurikabeFeasible (board 1 1 fun _ => 0) := by
      refine ⟨fun _ _ => true, (solves_board_iff one_pos).mpr
        ⟨fun x hx => by simp [shade] at hx, fun x _ _ h => (h rfl).elim,
          fun x hx => by simp [shade] at hx, fun x hx y hy => ?_, fun r c hr => by omega⟩⟩
      obtain rfl : x = y := Prod.ext (by have := hx.1; have := hy.1; omega)
        (by have := hx.2.1; have := hy.2.1; omega)
      exact .refl
    simp [reduce, h0, nurikabeDec, bitDecode_bitEncode, hs, hf, wellFormed_board]
  · have hw : WellFormed (board (10 * depth w.length (decodeCNF w)) (10 * (w.length + 2))
        (mark w.length (decodeCNF w))) := wellFormed_board (Nat.mul_pos (by decide)
          (Nat.mul_pos (by omega) (List.length_pos_iff.mpr h0))) (by omega)
    rw [reduce_eq h0, nurikabeDec, bitDecode_bitEncode, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, hw, true_and]
    exact (feasible_iff h0 fun c hc =>
      (decodeCNF_clause_length_le w c hc).trans (Nat.div_le_self _ _)).symm

end Emit

/-- **SAT reduces to NURIKABE.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Holzer, Klein and Kutrib (2004), Theorem 1; Holzer, Klein,
Kutrib and Ruepp (2011); McPhail (2003). -/
public theorem satDec_polyManyOneRed_nurikabe :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec nurikabeDec :=
  (CookLevin.Hardness.denseSatDec_npHard _ SatVerifier.Machine.satDec_mem_NP).trans
    denseSatDec_polyManyOneRed_nurikabe

end MetaMathlibExt.Complexity.NPComplete.Nurikabe
