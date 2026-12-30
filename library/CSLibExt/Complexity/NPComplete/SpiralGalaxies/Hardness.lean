/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SpiralGalaxiesDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.NPComplete.SpiralGalaxies.Completeness
import CSLibExt.Complexity.NPComplete.SpiralGalaxies.Soundness
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# SAT reduces to SPIRAL GALAXIES

`satDec_polyManyOneRed_spiralGalaxies` is a polynomial-time many-one reduction from SAT to SPIRAL
GALAXIES, through three-coloring. The puzzle of a graph (`graphPuzzle`) is the puzzle
`MatrixPuzzle.puzzle` of a matrix with two rows for each vertex and color, one column for each
vertex and three columns for each edge.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies

open MatrixPuzzle
open Cslib.Complexity Karp PolynomialEncoding
open MetaMathlibExt.BitstringEncoding

/-! ### The matrix of a graph -/

private def vertexCol (v i : ℕ) : Bool := decide (i % 2 = 0) && decide (i / 6 = v)

private def edgeCol (e : ℕ × ℕ) (c i : ℕ) : Bool :=
  decide (i % 2 = 1) && decide (i % 6 / 2 = c) && (decide (i / 6 = e.1) || decide (i / 6 = e.2))

private def columns (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ → Bool) :=
  (List.range n).map vertexCol ++ es.flatMap fun e => [edgeCol e 0, edgeCol e 1, edgeCol e 2]

private def matrix (n : ℕ) (es : List (ℕ × ℕ)) (i j : ℕ) : Bool :=
  (columns n es).getD j (fun _ => false) i

private def graphPuzzle (n : ℕ) (es : List (ℕ × ℕ)) : SpiralGalaxiesInstance :=
  puzzle (matrix n es) (2 * (3 * n)) (columns n es).length

private theorem matrix_spec {n : ℕ} {es : List (ℕ × ℕ)} {t : ℕ → Bool} :
    (∀ j < (columns n es).length, ∃ i < 2 * (3 * n), matrix n es i j = true ∧ t i = true) ↔
      (∀ v < n, ∃ i < 2 * (3 * n), vertexCol v i = true ∧ t i = true) ∧
        ∀ e ∈ es, ∀ c < 3, ∃ i < 2 * (3 * n), edgeCol e c i = true ∧ t i = true := by
  have h : (∀ j < (columns n es).length, ∃ i < 2 * (3 * n), matrix n es i j = true ∧ t i = true) ↔
      ∀ f ∈ columns n es, ∃ i < 2 * (3 * n), f i = true ∧ t i = true := by
    rw [List.forall_mem_iff_getElem]
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    simp [matrix, List.getD, hj]
  rw [h, columns]
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · intro h
    refine ⟨fun v hv => h _ (.inl ⟨v, hv, rfl⟩), fun e he c hc => h _ (.inr ⟨e, he, ?_⟩)⟩
    obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rintro ⟨h₁, h₂⟩ f (⟨v, hv, rfl⟩ | ⟨e, he, rfl | rfl | rfl⟩)
    · exact h₁ v hv
    · exact h₂ e he 0 (by omega)
    · exact h₂ e he 1 (by omega)
    · exact h₂ e he 2 (by omega)

/-- The puzzle of a graph has a solution exactly when the graph is three-colorable. -/
private theorem graphPuzzle_feasible_iff {n : ℕ} {es : List (ℕ × ℕ)} (hn : 0 < n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    SpiralGalaxiesFeasible (graphPuzzle n es) ↔ ∃ f : ℕ → Fin 3, ColProper f es := by
  constructor
  · intro h
    have hm : 0 < (columns n es).length := by simp [columns]; omega
    obtain ⟨t, ht, hs⟩ := exists_rows_of_feasible hm h
    obtain ⟨h₁, h₂⟩ := matrix_spec.1 hs
    -- a selected row of the column of a vertex gives its color
    have hcol : ∀ v < n, ∃ c : Fin 3, t (2 * (3 * v + c)) = true := by
      intro v hv
      obtain ⟨i, -, hi, hti⟩ := h₁ v hv
      simp only [vertexCol, Bool.and_eq_true, decide_eq_true_eq] at hi
      refine ⟨⟨i % 6 / 2, by omega⟩, ?_⟩
      rwa [show 2 * (3 * v + i % 6 / 2) = i by omega]
    choose! f hf using hcol
    refine ⟨f, fun e he heq => ?_⟩
    obtain ⟨hu, hv, -⟩ := hb e he
    obtain ⟨i, hi, hei, hti⟩ := h₂ e he (f e.1) (f e.1).2
    simp only [edgeCol, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hei
    obtain ⟨⟨hodd, hc⟩, hw⟩ := hei
    have hti' := ht (i / 2) (by omega)
    rw [show 2 * (i / 2) + 1 = i by omega, hti] at hti'
    have hfw : t (2 * (i / 2)) = true := by
      rcases hw with hw | hw
      · have := hf e.1 hu
        rwa [show 2 * (3 * e.1 + (f e.1 : ℕ)) = 2 * (i / 2) by omega] at this
      · have := hf e.2 hv
        rwa [show 2 * (3 * e.2 + (f e.2 : ℕ)) = 2 * (i / 2) by rw [← heq]; omega] at this
    rw [hfw] at hti'
    exact absurd hti' (by decide)
  · rintro ⟨f, hf⟩
    refine feasible_of_rows
      (fun i => if i % 2 = 0 then decide ((f (i / 6) : ℕ) = i % 6 / 2)
        else !decide ((f (i / 6) : ℕ) = i % 6 / 2)) (fun k _ => ?_)
      (matrix_spec.2 ⟨fun v hv => ⟨6 * v + 2 * (f v : ℕ), ?_, ?_, ?_⟩, fun e he c hc => ?_⟩)
    · rw [ite_eq_right (by omega), ite_eq_left (by omega),
        show (2 * k + 1) / 6 = 2 * k / 6 by omega,
        show (2 * k + 1) % 6 / 2 = 2 * k % 6 / 2 by omega]
    · have := (f v).2; omega
    · have := (f v).2
      simp only [vertexCol, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · have := (f v).2
      rw [ite_eq_left (by omega), show (6 * v + 2 * (f v : ℕ)) / 6 = v by omega]
      exact decide_eq_true (by omega)
    · obtain ⟨hu, hv, -⟩ := hb e he
      -- one of the two ends does not have the color `c`
      obtain ⟨w, hw, hwn, hwc⟩ : ∃ w, (w = e.1 ∨ w = e.2) ∧ w < n ∧ (f w : ℕ) ≠ c := by
        by_cases h : (f e.1 : ℕ) = c
        · exact ⟨e.2, .inr rfl, hv, fun h' => hf e he (Fin.ext (h.trans h'.symm))⟩
        · exact ⟨e.1, .inl rfl, hu, h⟩
      refine ⟨6 * w + 2 * c + 1, by omega, ?_, ?_⟩
      · simp only [edgeCol, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        omega
      · rw [ite_eq_right (by omega), show (6 * w + 2 * c + 1) / 6 = w by omega,
          show (6 * w + 2 * c + 1) % 6 / 2 = c by omega]
        simpa using hwc

/-! ### Writing the puzzle -/

section lists

variable {α β : Type}

private theorem map_range_double (K : ℕ) (g : ℕ → α) :
    (List.range (2 * K + 1)).map g =
      ((List.range K).flatMap fun k => [g (2 * k), g (2 * k + 1)]) ++ [g (2 * K)] := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [show 2 * (K + 1) + 1 = 2 * K + 1 + 1 + 1 by omega, List.range_succ, List.range_succ,
      List.map_append, List.map_append, ih, List.range_succ, List.flatMap_append]
    simp [show 2 * (K + 1) = 2 * K + 1 + 1 by omega]

private theorem flatMap_range_mul (k n : ℕ) (g : ℕ → List α) :
    (List.range (k * n)).flatMap g =
      (List.range n).flatMap fun v => (List.range k).flatMap fun q => g (k * v + q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, List.range_add, List.flatMap_append, ih, List.range_succ,
      List.flatMap_append, List.flatMap_map]
    simp

private theorem flatMap_range_getD (l : List β) (d : β) (F : β → List α) :
    ((List.range l.length).flatMap fun j => F (l.getD j d)) = l.flatMap F := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.flatMap_cons, ← ih]
    rfl

private theorem flatMap_range_strip (K : ℕ) (g : ℕ → List α) :
    (List.range (K + 3)).flatMap g =
      g 0 ++ (((List.range K).flatMap fun c => g (c + 1)) ++ (g (K + 1) ++ g (K + 2))) := by
  rw [show K + 3 = K + 1 + 1 + 1 by omega, List.range_succ, List.range_succ, List.flatMap_append,
    List.flatMap_append, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp

end lists

/-- The two entries of the row `2 * r + 1` of a puzzle at the left side and the middle of the cell
`(r, c)`. -/
private def cell (M : ℕ → ℕ → Bool) (N m r c : ℕ) : List Bool :=
  [mark M N m (2 * r + 1) (2 * c), mark M N m (2 * r + 1) (2 * c + 1)]

/-- The entries of a tile with entry `μ` in the middle of its row `a` of cells. -/
private def tileRow (a : ℕ) (μ : Bool) : List Bool :=
  (List.range 14).flatMap fun b => cell (fun _ _ => μ) 1 1 a (b + 1)

/-- The entries in the middle of the last two rows of cells below a tile. -/
private def lastRow (e : ℕ) : List Bool :=
  (List.range 14).flatMap fun b => cell (fun _ _ => false) 0 1 e (b + 1)

/-- The entries in the middle of the first cell of the row `q` of cells. -/
private def leftRow (q : ℕ) : List Bool := cell (fun _ _ => false) 6 1 q 0

/-- The entries in the middle of the last two cells of the row `q` of cells. -/
private def rightRow (q : ℕ) : List Bool :=
  [false, true, false, decide (¬ Free 6 1 q 0), false]

private theorem mark_eq (M : ℕ → ℕ → Bool) (N m r c : ℕ) :
    cell M N m r c = [decide (1 ≤ c ∧ Dom M N m r (c - 1)),
      decide (¬ Free N m r c ∧ ¬ Dom M N m r c ∧ ¬ (1 ≤ c ∧ Dom M N m r (c - 1)))] := by
  have h₁ : (2 * r + 1) / 2 = r := by omega
  have h₂ : 2 * c / 2 = c := by omega
  have h₃ : (2 * c + 1) / 2 = c := by omega
  have h₄ : (2 * r + 1) % 2 = 1 := by omega
  have h₅ : 2 * c % 2 = 0 := by omega
  have h₆ : (2 * c + 1) % 2 = 1 := by omega
  have h₇ : 2 ≤ 2 * c ↔ 1 ≤ c := by omega
  simp only [cell, mark, h₁, h₂, h₃, h₄, h₅, h₆, h₇, true_and, false_and, false_or, or_false,
    show ¬ (0 = 1) by decide, show ¬ (1 = 0) by decide]

private theorem cell_congr {M M' : ℕ → ℕ → Bool} {N N' m m' r r' c c' : ℕ}
    (hF : Free N m r c ↔ Free N' m' r' c') (hD : Dom M N m r c ↔ Dom M' N' m' r' c')
    (hD' : (1 ≤ c ∧ Dom M N m r (c - 1)) ↔ (1 ≤ c' ∧ Dom M' N' m' r' (c' - 1))) :
    cell M N m r c = cell M' N' m' r' c' := by
  simp only [mark_eq, hF, hD, hD']

private theorem cell_tile {M : ℕ → ℕ → Bool} {N m i j a b : ℕ} (hi : i < N) (hj : j < m)
    (ha : a < 8) (hb : b < 14) :
    cell M N m (8 * i + a) (14 * j + b + 1) = cell (fun _ _ => M i j) 1 1 a (b + 1) := by
  have hdom (b' : ℕ) (hb' : b' ≤ 14) : Dom M N m (8 * i + a) (14 * j + b') ↔
      Dom (fun _ _ => M i j) 1 1 a b' := by
    unfold Dom
    rw [show (8 * i + a) / 8 = i by omega]
    by_cases h : b' = 14
    · subst h; omega
    · rw [show (14 * j + b') / 14 = j by omega]
      refine and_congr (by omega) (and_congr (by omega) (and_congr (by omega)
        (and_congr (by omega) Iff.rfl)))
  refine cell_congr ?_ (hdom (b + 1) (by omega)) ?_
  · unfold Free
    exact or_congr (and_congr (by omega) (or_congr (and_congr (by omega) (by omega))
      (or_congr (and_congr (by omega) (by omega)) (or_congr (and_congr (by omega) (by omega))
        (by omega))))) (by omega)
  · rw [show 14 * j + b + 1 - 1 = 14 * j + b by omega, hdom b (by omega)]
    simp


private theorem cell_left {M : ℕ → ℕ → Bool} {n m v q : ℕ} (hv : v < n) (hq : q < 48) :
    cell M (2 * (3 * n)) m (48 * v + q) 0 = leftRow q := by
  refine cell_congr ?_ (by unfold Dom; omega) (by omega)
  unfold Free
  exact or_congr (and_congr (by omega) (by omega)) (by omega)

private theorem cell_right {M : ℕ → ℕ → Bool} {n m v q : ℕ} (hv : v < n) (hq : q < 48) :
    cell M (2 * (3 * n)) m (48 * v + q) (14 * m + 1) ++
      cell M (2 * (3 * n)) m (48 * v + q) (14 * m + 2) ++
        [mark M (2 * (3 * n)) m (2 * (48 * v + q) + 1) (2 * (14 * m + 3))] = rightRow q := by
  have hd (c : ℕ) (hc : 14 * m ≤ c) : ¬ Dom M (2 * (3 * n)) m (48 * v + q) c := by
    unfold Dom; omega
  have hF : ¬ Free (2 * (3 * n)) m (48 * v + q) (14 * m + 1) := by unfold Free; omega
  have hF' : Free (2 * (3 * n)) m (48 * v + q) (14 * m + 2) ↔ Free 6 1 q 0 := by
    unfold Free
    exact or_congr (and_congr (by omega) (by omega)) (by omega)
  have hlast := (List.cons.inj (mark_eq M (2 * (3 * n)) m (48 * v + q) (14 * m + 3))).1
  rw [hlast, mark_eq, mark_eq]
  simp [hd, hF, hF', rightRow]

private theorem cell_last {M : ℕ → ℕ → Bool} {N m j e b : ℕ} (hj : j < m) (hb : b < 14) :
    cell M N m (8 * N + e) (14 * j + b + 1) = cell (fun _ _ => false) 0 1 e (b + 1) := by
  refine cell_congr ?_ (by unfold Dom; omega) (by unfold Dom; omega)
  unfold Free
  exact or_congr (by omega) (by omega)

private theorem cell_last_left {M : ℕ → ℕ → Bool} {N m e : ℕ} :
    cell M N m (8 * N + e) 0 = [false, true] := by
  have hF : ¬ Free N m (8 * N + e) 0 := by unfold Free; omega
  have hd : ¬ Dom M N m (8 * N + e) 0 := by unfold Dom; omega
  simp [mark_eq, hF, hd]

private theorem cell_last_right {M : ℕ → ℕ → Bool} {N m e : ℕ} :
    cell M N m (8 * N + e) (14 * m + 1) ++ cell M N m (8 * N + e) (14 * m + 2) ++
      [mark M N m (2 * (8 * N + e) + 1) (2 * (14 * m + 3))] =
        [false, true, false, true, false] := by
  have hd (c : ℕ) : ¬ Dom M N m (8 * N + e) c := by unfold Dom; omega
  have hF : ¬ Free N m (8 * N + e) (14 * m + 1) := by unfold Free; omega
  have hF' : ¬ Free N m (8 * N + e) (14 * m + 2) := by unfold Free; omega
  have hlast := (List.cons.inj (mark_eq M N m (8 * N + e) (14 * m + 3))).1
  rw [hlast, mark_eq, mark_eq]
  simp [hd, hF, hF']

/-- The row `2 * r + 1` of a puzzle, cut into its first cell, its tiles and its last two cells. -/
private theorem row_eq (M : ℕ → ℕ → Bool) (N m r : ℕ) :
    (List.range (2 * (14 * m + 3) + 1)).map (mark M N m (2 * r + 1)) =
      cell M N m r 0 ++ ((List.range m).flatMap (fun j => (List.range 14).flatMap fun b =>
        cell M N m r (14 * j + b + 1)) ++ (cell M N m r (14 * m + 1) ++
          cell M N m r (14 * m + 2) ++ [mark M N m (2 * r + 1) (2 * (14 * m + 3))])) := by
  rw [map_range_double]
  change (List.range (14 * m + 3)).flatMap (cell M N m r) ++ _ = _
  rw [flatMap_range_strip, flatMap_range_mul]
  simp only [List.append_assoc]

private theorem flatMap_range_congr {α : Type} {k : ℕ} {f g : ℕ → List α}
    (h : ∀ i < k, f i = g i) : (List.range k).flatMap f = (List.range k).flatMap g :=
  List.flatMap_congr fun i hi => h i (List.mem_range.1 hi)

/-- The rows of the puzzle of a graph, in terms of the columns of its matrix. -/
private theorem graphPuzzle_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    graphPuzzle n es =
      ((List.range n).flatMap fun v => (List.range 48).flatMap fun q =>
        [[false, false] ++ ((columns n es).flatMap (fun _ => List.replicate 28 false) ++
            List.replicate 5 false),
          leftRow q ++ ((columns n es).flatMap (fun f => tileRow (q % 8) (f (6 * v + q / 8))) ++
            rightRow q)]) ++
      (((List.range 2).flatMap fun e =>
        [[false, false] ++ ((columns n es).flatMap (fun _ => List.replicate 28 false) ++
            List.replicate 5 false),
          [false, true] ++ ((columns n es).flatMap (fun _ => lastRow e) ++
            [false, true, false, true, false])]) ++
        [[false, false] ++ ((columns n es).flatMap (fun _ => List.replicate 28 false) ++
            List.replicate 5 false)]) := by
  set M := matrix n es with hM
  set m := (columns n es).length with hm
  have hblank (r : ℕ) : (List.range (2 * (14 * m + 3) + 1)).map (mark M (2 * (3 * n)) m (2 * r)) =
      [false, false] ++ ((columns n es).flatMap (fun _ => List.replicate 28 false) ++
        List.replicate 5 false) := by
    have hlen : ∀ l : List (ℕ → Bool),
        l.flatMap (fun _ => List.replicate 28 false) = List.replicate (28 * l.length) false := by
      intro l
      induction l with
      | nil => rfl
      | cons f l ih =>
        rw [List.flatMap_cons, ih, ← List.replicate_add, List.length_cons]
        congr 1; omega
    rw [hlen, ← List.replicate_add, show [false, false] = List.replicate 2 false from rfl,
      ← List.replicate_add, List.eq_replicate_iff]
    refine ⟨by simp; omega, fun b hb => ?_⟩
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hb
    exact decide_eq_false (by omega)
  have htile (v q : ℕ) (hv : v < n) (hq : q < 48) :
      (List.range (2 * (14 * m + 3) + 1)).map (mark M (2 * (3 * n)) m (2 * (48 * v + q) + 1)) =
        leftRow q ++ ((columns n es).flatMap (fun f => tileRow (q % 8) (f (6 * v + q / 8))) ++
          rightRow q) := by
    rw [row_eq, cell_left hv hq, cell_right hv hq,
      ← flatMap_range_getD (columns n es) (fun _ => false)]
    congr 2
    refine flatMap_range_congr fun j hj => flatMap_range_congr fun b hb => ?_
    rw [show 48 * v + q = 8 * (6 * v + q / 8) + q % 8 by omega]
    exact cell_tile (by omega) hj (by omega) hb
  have hlast (e : ℕ) :
      (List.range (2 * (14 * m + 3) + 1)).map
        (mark M (2 * (3 * n)) m (2 * (8 * (2 * (3 * n)) + e) + 1)) =
        [false, true] ++ ((columns n es).flatMap (fun _ => lastRow e) ++
          [false, true, false, true, false]) := by
    rw [row_eq, cell_last_left, cell_last_right,
      ← flatMap_range_getD (columns n es) (fun _ => false)]
    congr 2
    exact flatMap_range_congr fun j hj => flatMap_range_congr fun b hb => cell_last hj hb
  change (List.range (2 * (8 * (2 * (3 * n)) + 2) + 1)).map (fun a =>
    (List.range (2 * (14 * m + 3) + 1)).map (mark M (2 * (3 * n)) m a)) = _
  have hsplit : List.range (8 * (2 * (3 * n)) + 2) =
      List.range (48 * n) ++ (List.range 2).map (48 * n + ·) := by
    rw [show 8 * (2 * (3 * n)) = 48 * n by omega, List.range_add]
  rw [map_range_double, hsplit, List.flatMap_append, List.flatMap_map, flatMap_range_mul, hblank,
    List.append_assoc]
  congr 1
  · refine flatMap_range_congr fun v hv => flatMap_range_congr fun q hq => ?_
    rw [hblank, htile v q hv hq]
  · congr 1
    refine flatMap_range_congr fun e he => ?_
    rw [show 48 * n = 8 * (2 * (3 * n)) by omega, hblank, hlast]

/-! ### Polynomial time -/

section raw

variable {α β : Type} [MetaMathlibExt.BitstringEncoding α] [MetaMathlibExt.BitstringEncoding β]

private theorem raw_flatMap_const {ι : Type} (l : List ι) {f : ι → α → List β}
    (hf : ∀ i, PolyRaw (f i)) : PolyRaw fun a => l.flatMap fun i => f i a := by
  induction l with
  | nil => exact PolyRaw.nil
  | cons i l ih => exact (hf i).append ih

omit [MetaMathlibExt.BitstringEncoding β] in
private theorem flatMap_columns (n : ℕ) (es : List (ℕ × ℕ)) (H : (ℕ → Bool) → List β) :
    (columns n es).flatMap H = (List.range n).flatMap (fun v => H (vertexCol v)) ++
      es.flatMap fun e => H (edgeCol e 0) ++ (H (edgeCol e 1) ++ H (edgeCol e 2)) := by
  rw [columns, List.flatMap_append, List.flatMap_map, List.flatMap_assoc]
  simp

/-- A map over the columns of the matrix of a graph is polynomial-time when it is so on the columns
of the vertices and on the three columns of each edge. -/
private theorem raw_flatMap_columns {x : α → List Bool} {es : α → List (ℕ × ℕ)}
    {H : α → (ℕ → Bool) → List β} (hx : PolyRaw x) (hes : PolyRaw es)
    (hv : PolyRaw fun p : α × ℕ => H p.1 (vertexCol p.2))
    (he : ∀ c, PolyRaw fun p : α × (ℕ × ℕ) => H p.1 (edgeCol p.2 c)) :
    PolyRaw fun a => (columns (x a).length (es a)).flatMap (H a) :=
  ((PolyRaw.listFlatMap (f := fun a v => H a (vertexCol v)) (hx.comp PolyRaw.rangeLength) hv).append
    (PolyRaw.listFlatMap (f := fun a e =>
      H a (edgeCol e 0) ++ (H a (edgeCol e 1) ++ H a (edgeCol e 2))) hes
      ((he 0).append ((he 1).append (he 2))))).congr fun _ => (flatMap_columns _ _ _).symm

end raw

private abbrev GraphInput := List Bool × List (ℕ × ℕ)

private theorem raw_tiles {q : ℕ} (hq : q < 48) :
    PolyRaw fun p : GraphInput × ℕ => (columns p.1.1.length p.1.2).flatMap fun f =>
      tileRow (q % 8) (f (6 * p.2 + q / 8)) := by
  have hv : PolyRaw fun p : (GraphInput × ℕ) × ℕ =>
      tileRow (q % 8) (vertexCol p.2 (6 * p.1.2 + q / 8)) := by
    have hv : PolyRaw fun p : (GraphInput × ℕ) × ℕ => decide (p.1.2 = p.2) :=
      ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd).comp PolyRaw.natEq
    refine (hv.ite (PolyRaw.const (tileRow (q % 8) (decide (q / 8 % 2 = 0))))
      (PolyRaw.const (tileRow (q % 8) false))).congr fun p => ?_
    have h : vertexCol p.2 (6 * p.1.2 + q / 8) =
        (decide (q / 8 % 2 = 0) && decide (p.1.2 = p.2)) := by
      rw [vertexCol, show (6 * p.1.2 + q / 8) % 2 = q / 8 % 2 by omega,
        show (6 * p.1.2 + q / 8) / 6 = p.1.2 by omega]
    rw [h]
    cases decide (p.1.2 = p.2) <;>
      simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have he (c : ℕ) : PolyRaw fun p : (GraphInput × ℕ) × (ℕ × ℕ) =>
      tileRow (q % 8) (edgeCol p.2 c (6 * p.1.2 + q / 8)) := by
    have hw : PolyRaw fun p : (GraphInput × ℕ) × (ℕ × ℕ) => p.1.2 := PolyRaw.fst.comp PolyRaw.snd
    have he : PolyRaw fun p : (GraphInput × ℕ) × (ℕ × ℕ) =>
        (decide (p.1.2 = p.2.1) || decide (p.1.2 = p.2.2)) :=
      PolyRaw.boolOp (· || ·) ((hw.pair (PolyRaw.snd.comp PolyRaw.fst)).comp PolyRaw.natEq)
        ((hw.pair (PolyRaw.snd.comp PolyRaw.snd)).comp PolyRaw.natEq)
    refine (he.ite (PolyRaw.const (tileRow (q % 8)
      (decide (q / 8 % 2 = 1) && decide (q / 8 % 6 / 2 = c))))
      (PolyRaw.const (tileRow (q % 8) false))).congr fun p => ?_
    have h : edgeCol p.2 c (6 * p.1.2 + q / 8) =
        (decide (q / 8 % 2 = 1) && decide (q / 8 % 6 / 2 = c) &&
          (decide (p.1.2 = p.2.1) || decide (p.1.2 = p.2.2))) := by
      rw [edgeCol, show (6 * p.1.2 + q / 8) % 2 = q / 8 % 2 by omega,
        show (6 * p.1.2 + q / 8) % 6 = q / 8 % 6 by omega,
        show (6 * p.1.2 + q / 8) / 6 = p.1.2 by omega]
    rw [h]
    cases (decide (p.1.2 = p.2.1) || decide (p.1.2 = p.2.2)) <;>
      simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  exact raw_flatMap_columns (α := GraphInput × ℕ) (x := fun p => p.1.1) (es := fun p => p.1.2)
    (H := fun p f => tileRow (q % 8) (f (6 * p.2 + q / 8)))
    (PolyRaw.fst.comp PolyRaw.fst) (PolyRaw.fst.comp PolyRaw.snd) hv he

/-- **The puzzle of a graph is written in polynomial time**, when the number of vertices is given
in unary. -/
private theorem raw_graphPuzzle :
    PolyRaw fun p : GraphInput => graphPuzzle p.1.length p.2 := by
  have hconst (l : List Bool) :
      PolyRaw fun p : GraphInput => (columns p.1.length p.2).flatMap fun _ => l :=
    raw_flatMap_columns (H := fun _ _ => l) PolyRaw.fst PolyRaw.snd (PolyRaw.const l)
      fun _ => PolyRaw.const l
  have hblank : PolyRaw fun p : GraphInput => [false, false] ++
      ((columns p.1.length p.2).flatMap (fun _ => List.replicate 28 false) ++
        List.replicate 5 false) :=
    (PolyRaw.const _).append ((hconst _).append (PolyRaw.const _))
  have htile (q : ℕ) (hq : q < 48) : PolyRaw fun p : GraphInput × ℕ =>
      leftRow q ++ ((columns p.1.1.length p.1.2).flatMap
        (fun f => tileRow (q % 8) (f (6 * p.2 + q / 8))) ++ rightRow q) :=
    (PolyRaw.const _).append ((raw_tiles hq).append (PolyRaw.const _))
  have hlast (e : ℕ) : PolyRaw fun p : GraphInput => [false, true] ++
      ((columns p.1.length p.2).flatMap (fun _ => lastRow e) ++
        [false, true, false, true, false]) :=
    (PolyRaw.const _).append ((hconst _).append (PolyRaw.const _))
  refine PolyRaw.congr ?_ fun p => (graphPuzzle_eq p.1.length p.2).symm
  refine PolyRaw.append ?_ (PolyRaw.append ?_ hblank.singleton)
  · refine PolyRaw.listFlatMap (h := fun p : GraphInput => List.range p.1.length)
      (f := fun p v => (List.range 48).flatMap fun q => [[false, false] ++
        ((columns p.1.length p.2).flatMap (fun _ => List.replicate 28 false) ++
          List.replicate 5 false), leftRow q ++ ((columns p.1.length p.2).flatMap
            (fun f => tileRow (q % 8) (f (6 * v + q / 8))) ++ rightRow q)])
      (PolyRaw.fst.comp PolyRaw.rangeLength) ?_
    refine PolyRaw.congr (raw_flatMap_const (List.finRange 48)
      (f := fun (q : Fin 48) (p : GraphInput × ℕ) => [[false, false] ++
        ((columns p.1.1.length p.1.2).flatMap (fun _ => List.replicate 28 false) ++
          List.replicate 5 false), leftRow q ++ ((columns p.1.1.length p.1.2).flatMap
            (fun f => tileRow (q % 8) (f (6 * p.2 + q / 8))) ++ rightRow q)])
      fun q => (PolyRaw.fst.comp hblank).cons (htile q q.2).singleton) fun p => ?_
    rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  · exact raw_flatMap_const (List.range 2) fun e => hblank.cons (hlast e).singleton

/-! ### The reduction from SAT -/

open GraphColoring.Hardness GraphColoring.Transducer
open StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private theorem two_mul_length_le (es : List (ℕ × ℕ)) : 2 * es.length ≤ (edgeBits es).length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

/-- A map from graphs, given by a list of edges and a bit string whose length bounds the vertices,
reduces SAT to a problem that decides three-colorability of the graph. -/
private theorem satDec_reduces_of_graph {β : Type} [MetaMathlibExt.BitstringEncoding β]
    {D : MetaMathlibExt.ComplexityTheory.DecisionProblem} {f : ℕ → List (ℕ × ℕ) → β}
    (hf : PolyRaw fun p : List Bool × List (ℕ × ℕ) => f p.1.length p.2)
    (hD : ∀ n es, 0 < n → (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) →
      (D (bitEncode (f n es)) = true ↔ ∃ c : ℕ → Fin 3, ColProper c es)) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec D := by
  obtain ⟨write, hw, hwrites⟩ := (PolyRaw.fst.pair (PolyRaw.snd.comp (PolyRaw.snd.comp
    PolyRaw.fst)) : PolyRaw fun p : List Bool × GraphColoring.GraphColoringInstance =>
      (p.1, p.2.2.1)).comp hf
  -- the unary code of a graph, taken three times, bounds the vertices of its colouring gadgets
  have hpad : IsPolyTime fun x : List Bool => x ++ x ++ x :=
    polyAppend (polyAppend polyId polyId) polyId
  refine ⟨fun x => write (delimit (bitEncode (reduceCol x ++ reduceCol x ++ reduceCol x)) ++
    convF (reduceCol x)), (isPolyTime_reduceCol.comp (polyAppend
      ((hpad.comp polyEncode).comp polyDelimit) isPolyTime_convF)).comp hw, fun x => ?_⟩
  obtain ⟨n, es, heq, hb⟩ := reduceCol_range x
  have bounds : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hlen : n + 3 * es.length < (encodeE n es ++ encodeE n es ++ encodeE n es).length := by
    have h := two_mul_length_le es
    simp only [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hg : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨_, hu, hv, hne, _⟩ := (gad_good n es n le_rfl bounds).2 e he
    exact ⟨hu, hv, hne⟩
  change Cslib.CookLevin.satDec x = D (write (delimit (bitEncode (reduceCol x ++ reduceCol x ++
    reduceCol x)) ++ convF (reduceCol x)))
  rw [satDec_eq_col3Dec_reduceCol, heq, convF_encodeE, ← PolyRaw.encode_pair, hwrites,
    Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right bounds, ← colorable_target_iff hb]
  change (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper hg]
  refine (hD (encodeE n es ++ encodeE n es ++ encodeE n es).length (gad n es) (by omega)
    fun e he => ?_).symm
  obtain ⟨hu, hv, hne⟩ := hg e he
  exact ⟨hu.trans hlen, hv.trans hlen, hne⟩

/-- **SAT reduces to SPIRAL GALAXIES.** The reduction is polynomial-time and preserves the decision
on every bit string.

The reduction is derived here. For the underlying NP-hardness result: E. Friedman, "Spiral Galaxies
Puzzles are NP-complete", manuscript, Stetson University (2002) (not read; unverified). -/
public theorem satDec_polyManyOneRed_spiralGalaxies :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec spiralGalaxiesDec :=
  satDec_reduces_of_graph raw_graphPuzzle fun n es hn hb => by
    simp only [spiralGalaxiesDec, bitDecode_bitEncode, decide_eq_true_eq]
    have hw : WellFormed (graphPuzzle n es) := wellFormed_board (by omega) (by omega)
    rw [and_iff_right hw, graphPuzzle_feasible_iff hn hb]

end MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies
