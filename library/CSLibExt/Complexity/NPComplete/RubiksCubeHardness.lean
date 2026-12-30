/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RubiksCubeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Algebra.BigOperators.Fin
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to RUBIK'S CUBE (n × n × n, Slice Turn Metric)
-/

namespace MetaMathlibExt.Complexity.NPComplete.RubiksCube

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected

private abbrev HInst := HamiltonianPathUndirectedInstance

/-! ### Sticker positions and half turns -/

private abbrev Pos (n : ℕ) := Fin 3 × Bool × Fin n × Fin n

private def halfPos {n : ℕ} (b : Fin 3) (x : Pos n) : Pos n :=
  let p := stickerCubie x.1 x.2.1 x.2.2.1 x.2.2.2
  let q : Fin 3 → Fin n := fun c => if c = b then p c else (p c).rev
  (x.1, if x.1 = b then x.2.1 else !x.2.1, q (x.1 + 1), q (x.1 + 2))

private def cub {n : ℕ} (x : Pos n) : Fin 3 → Fin n := stickerCubie x.1 x.2.1 x.2.2.1 x.2.2.2

private theorem turn_two {n : ℕ} (b : Fin 3) (x : Pos n) :
    (turnSticker b)^[2] x = halfPos b x := by
  obtain ⟨a, s, u, v⟩ := x
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  fin_cases a <;> fin_cases b <;> cases s <;> simp [turnSticker, halfPos, stickerCubie, Fin.ext_iff]

private theorem cub_halfPos {n : ℕ} (b : Fin 3) (x : Pos n) (c : Fin 3) :
    cub (halfPos b x) c = if c = b then cub x c else (cub x c).rev := by
  obtain ⟨a, s, u, v⟩ := x
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  fin_cases a <;> fin_cases b <;> fin_cases c <;> cases s <;>
    simp [cub, halfPos, stickerCubie, Fin.ext_iff, Fin.rev] <;> omega

private theorem halfPos_halfPos {n : ℕ} (b : Fin 3) (x : Pos n) : halfPos b (halfPos b x) = x := by
  obtain ⟨a, s, u, v⟩ := x
  fin_cases a <;> fin_cases b <;> cases s <;> simp [halfPos, stickerCubie]

private def posOf {n : ℕ} (m : Fin 3 × Fin n × Fin 3) (x : Pos n) : Pos n :=
  if cub x m.1 = m.2.1 then (turnSticker m.1)^[(m.2.2 : ℕ) + 1] x else x

private def posOfs {n : ℕ} : List (Fin 3 × Fin n × Fin 3) → Pos n → Pos n
  | [], x => x
  | m :: ms, x => posOf m (posOfs ms x)

private def colourAt {n : ℕ} (C : Config n) (x : Pos n) : ℕ := C x.1 x.2.1 x.2.2.1 x.2.2.2

private theorem applyMoves_eq {n : ℕ} (ms : List (Fin 3 × Fin n × Fin 3)) :
    ∀ (C : Config n) (a : Fin 3) (s : Bool) (u v : Fin n),
      applyMoves ms C a s u v = colourAt C (posOfs ms (a, s, u, v)) := by
  induction ms with
  | nil => intro C a s u v; rfl
  | cons m ms ih =>
    intro C a s u v
    change applyMoves ms (applyMove m C) a s u v = _
    rw [ih]
    simp only [posOfs]
    generalize posOfs ms (a, s, u, v) = y
    obtain ⟨a', s', u', v'⟩ := y
    simp only [colourAt, posOf, applyMove, cub]
    by_cases h : stickerCubie a' s' u' v' m.1 = m.2.1 <;> simp [h]

private theorem posOfs_append {n : ℕ} (l₁ l₂ : List (Fin 3 × Fin n × Fin 3)) (x : Pos n) :
    posOfs (l₁ ++ l₂) x = posOfs l₁ (posOfs l₂ x) := by
  induction l₁ with
  | nil => rfl
  | cons m l ih => simp only [List.cons_append, posOfs, ih]

/-- A half turn of the slice of axis `b` at index `j`, on positions. -/
private def hs {n : ℕ} (b : Fin 3) (j : Fin n) (x : Pos n) : Pos n :=
  if cub x b = j then halfPos b x else x

private theorem posOf_half {n : ℕ} (b : Fin 3) (j : Fin n) (x : Pos n) :
    posOf (b, j, 1) x = hs b j x := by
  unfold posOf hs
  split
  · exact turn_two b x
  · rfl

private theorem cub_hs {n : ℕ} (b : Fin 3) (j : Fin n) (x : Pos n) (c : Fin 3) :
    cub (hs b j x) c = if cub x b = j ∧ c ≠ b then (cub x c).rev else cub x c := by
  unfold hs
  split_ifs with h1 h2 <;> simp_all [cub_halfPos]

private theorem hs_hs {n : ℕ} (b : Fin 3) (j : Fin n) (x : Pos n) : hs b j (hs b j x) = x := by
  unfold hs
  split_ifs with h1 h2
  · exact halfPos_halfPos b x
  · simp [cub_halfPos, h1] at h2
  · rfl

/-! ### Column half turns -/

/-- The half turns of the x-slices at the given indices. -/
private def colMoves {n : ℕ} (js : List (Fin n)) : List (Fin 3 × Fin n × Fin 3) :=
  js.map fun j => (0, j, 1)

private theorem posOfs_colMoves {n : ℕ} {js : List (Fin n)} (hd : js.Nodup) (x : Pos n) :
    posOfs (colMoves js) x = if cub x 0 ∈ js then halfPos 0 x else x := by
  induction js with
  | nil => simp [colMoves, posOfs]
  | cons j js ih =>
    rw [List.nodup_cons] at hd
    simp only [colMoves, List.map_cons, posOfs] at ih ⊢
    rw [ih hd.2, posOf_half]
    by_cases hx : cub x 0 ∈ js
    · have hj : cub x 0 ≠ j := fun h => hd.1 (h ▸ hx)
      simp [hs, hx, cub_halfPos, hj]
    · simp only [hx, ↓reduceIte, hs, List.mem_cons, or_false]

/-- The column half turns at `js`, on positions. -/
private def cx {n : ℕ} (js : List (Fin n)) (x : Pos n) : Pos n :=
  if cub x 0 ∈ js then halfPos 0 x else x

private theorem cub_cx {n : ℕ} (js : List (Fin n)) (x : Pos n) (c : Fin 3) :
    cub (cx js x) c = if cub x 0 ∈ js ∧ c ≠ 0 then (cub x c).rev else cub x c := by
  unfold cx
  split_ifs with h1 h2 <;> simp_all [cub_halfPos]

private theorem cx_cx {n : ℕ} (js : List (Fin n)) (x : Pos n) : cx js (cx js x) = x := by
  unfold cx
  split_ifs with h1 h2
  · exact halfPos_halfPos 0 x
  · simp [cub_halfPos, h1] at h2
  · rfl

/-- The block of a row: column half turns, the half turn of the y-slice `r`, the columns again. -/
private def block {n : ℕ} (js : List (Fin n)) (r : Fin n) : List (Fin 3 × Fin n × Fin 3) :=
  colMoves js ++ [(1, r, 1)] ++ colMoves js

private theorem posOfs_block {n : ℕ} {js : List (Fin n)} (hd : js.Nodup) (r : Fin n) (x : Pos n) :
    posOfs (block js r) x = cx js (hs 1 r (cx js x)) := by
  simp only [block, posOfs_append, posOfs_colMoves hd, posOfs, posOf_half]
  rfl

private theorem block_invol {n : ℕ} {js : List (Fin n)} (hd : js.Nodup) (r : Fin n) (x : Pos n) :
    posOfs (block js r) (posOfs (block js r) x) = x := by
  simp only [posOfs_block hd, cx_cx, hs_hs]

private theorem cub_block {n : ℕ} {js : List (Fin n)} (hd : js.Nodup) (r : Fin n) (x : Pos n) :
    cub (posOfs (block js r) x) 1 = cub x 1 ∨ cub (posOfs (block js r) x) 1 = (cub x 1).rev := by
  rw [posOfs_block hd]
  simp only [cub_cx, cub_hs]
  split_ifs <;> simp

private theorem block_fix {n : ℕ} {js : List (Fin n)} (hd : js.Nodup) (r : Fin n) (x : Pos n)
    (h1 : cub x 1 ≠ r) (h2 : cub x 1 ≠ r.rev) : posOfs (block js r) x = x := by
  rw [posOfs_block hd]
  have : cub (cx js x) 1 ≠ r := by
    rw [cub_cx]
    split_ifs
    · intro h; exact h2 (by rw [← h, Fin.rev_rev])
    · exact h1
  simp only [hs, this, ↓reduceIte, cx_cx]

private theorem block_comm {n : ℕ} {js ks : List (Fin n)} (hj : js.Nodup) (hk : ks.Nodup)
    {r t : Fin n}
    (h1 : r ≠ t) (h2 : r ≠ t.rev) (x : Pos n) :
    posOfs (block js r) (posOfs (block ks t) x) = posOfs (block ks t) (posOfs (block js r) x) := by
  have h3 : r.rev ≠ t := fun h => h2 (by rw [← h, Fin.rev_rev])
  have h4 : r.rev ≠ t.rev := fun h => h1 (Fin.rev_injective h)
  by_cases hx : cub x 1 = r ∨ cub x 1 = r.rev
  · have e : posOfs (block ks t) x = x := by
      apply block_fix hk <;> rcases hx with hx | hx <;> rw [hx] <;> assumption
    rw [e]
    symm
    apply block_fix hk
    · rcases cub_block hj r x with h | h <;> rw [h] <;> rcases hx with hx | hx <;> simp [*]
    · rcases cub_block hj r x with h | h <;> rw [h] <;> rcases hx with hx | hx <;>
        simp [Fin.rev_rev, *]
  · simp only [not_or] at hx
    have e : posOfs (block js r) x = x := block_fix hj r x hx.1 hx.2
    rw [e]
    apply block_fix hj
    · rcases cub_block hk t x with h | h <;> rw [h]
      · exact hx.1
      · intro h'; exact hx.2 (by rw [← h', Fin.rev_rev])
    · rcases cub_block hk t x with h | h <;> rw [h]
      · exact hx.2
      · intro h'; exact hx.1 (by rw [← Fin.rev_rev (cub x 1), h', Fin.rev_rev])

/-! ### Products of commuting involutions -/

section Family

variable {ι : Type} {n : ℕ} (B : ι → Pos n → Pos n)

private def G (l : List ι) (x : Pos n) : Pos n := l.foldr (fun v y => B v y) x

variable {B}

private theorem comm_G (hc : ∀ a b x, B a (B b x) = B b (B a x)) (a : ι) (l : List ι) (x : Pos n) :
    B a (G B l x) = G B l (B a x) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [G, List.foldr_cons] at ih ⊢; rw [hc, ih]

private theorem G_perm (hc : ∀ a b x, B a (B b x) = B b (B a x)) {l l' : List ι} (h : l.Perm l') :
    G B l = G B l' := by
  induction h with
  | nil => rfl
  | cons a _ ih => funext x; change B a (G B _ x) = B a (G B _ x); rw [ih]
  | swap a b l => funext x; simp only [G, List.foldr_cons]; rw [hc]
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

private theorem G_G (hc : ∀ a b x, B a (B b x) = B b (B a x)) (hi : ∀ a x, B a (B a x) = x)
    (l : List ι) (x : Pos n) : G B l (G B l x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    change B a (G B l (B a (G B l x))) = x
    rw [← comm_G hc a l, hi, ih]

end Family

/-! ### The solution word -/

private def symmDiff' {n : ℕ} (A B : List (Fin n)) : List (Fin n) :=
  A.filter (fun y => decide (y ∉ B)) ++ B.filter (fun y => decide (y ∉ A))

private theorem posOfs_colMoves_symm {n : ℕ} {A B : List (Fin n)} (hA : A.Nodup) (hB : B.Nodup)
    (x : Pos n) : posOfs (colMoves (symmDiff' A B)) x = cx A (cx B x) := by
  have hd : (symmDiff' A B).Nodup := by
    refine List.Nodup.append (hA.filter _) (hB.filter _) ?_
    intro y hy hy'
    simp only [List.mem_filter, decide_eq_true_eq] at hy hy'
    exact hy.2 hy'.1
  rw [posOfs_colMoves hd]
  have hc0 : cub (halfPos 0 x) 0 = cub x 0 := by simp [cub_halfPos]
  unfold cx
  simp only [symmDiff', List.mem_append, List.mem_filter, decide_eq_true_eq]
  by_cases h1 : cub x 0 ∈ A <;> by_cases h2 : cub x 0 ∈ B <;>
    simp [h1, h2, hc0, halfPos_halfPos]

section Sol

variable {ι : Type} {n : ℕ} (cols : ι → List (Fin n)) (row : ι → Fin n)

private def sol : List (Fin n) → List ι → List (Fin 3 × Fin n × Fin 3)
  | prev, [] => colMoves prev
  | prev, v :: vs => colMoves (symmDiff' prev (cols v)) ++ [(1, row v, 1)] ++ sol (cols v) vs

variable {cols row}

private theorem posOfs_sol (hnd : ∀ v, (cols v).Nodup) (vs : List ι) :
    ∀ (prev : List (Fin n)), prev.Nodup → ∀ x,
      posOfs (sol cols row prev vs) x =
        cx prev (G (fun v => posOfs (block (cols v) (row v))) vs x) := by
  induction vs with
  | nil =>
    intro prev hp x
    simp only [sol, posOfs_colMoves hp, G, List.foldr_nil, cx]
    by_cases h : cub x 0 ∈ prev <;> simp [h]
  | cons v vs ih =>
    intro prev hp x
    simp only [sol, posOfs_append, posOfs_colMoves_symm hp (hnd v), posOfs, posOf_half,
      ih _ (hnd v), G, List.foldr_cons]
    rw [posOfs_block (hnd v)]

end Sol

/-! ### The scramble of a graph -/

-- The number of rows per vertex exceeds the allowance for non-row turns.
private def copies (i : HInst) : ℕ := 4 * i.2.length + 3

private theorem copies_pos (i : HInst) : 0 < copies i := by unfold copies; omega

private def height (i : HInst) : ℕ := i.1 * copies i

private abbrev Row (i : HInst) := Fin i.1 × Fin (copies i)

private def expand (i : HInst) (vs : List (Fin i.1)) : List (Row i) :=
  vs.flatMap fun v => (List.finRange (copies i)).map (v, ·)

private def rows (i : HInst) := expand i (List.finRange i.1)

private theorem rows_mem (i : HInst) (r : Row i) : r ∈ rows i := by
  simp [rows, expand, List.mem_flatMap, List.mem_map]

private theorem rows_nodup (i : HInst) : (rows i).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun v _ => (List.nodup_finRange _).map ?_, ?_⟩
  · exact fun _ _ h => (Prod.mk.inj h).2
  · apply (List.nodup_finRange i.1).imp
    intro v w h x hx hx'
    simp only [List.mem_map] at hx hx'
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨b, _, e⟩ := hx'
    exact h (Prod.mk.inj e).1.symm

private def scale (i : HInst) : ℕ := height i + i.2.length

private def budget (i : HInst) : ℕ := height i + 2 * (2 * i.2.length + 1 - i.1)

/-- The side length: large enough that the moves of the scramble and of any solution within the
budget leave untouched stickers on every face. -/
private def side (i : HInst) : ℕ := 8 * (budget i + 4 * scale i) + 8

private theorem side_pos (i : HInst) : 0 < side i := by unfold side; omega

private def colOf (i : HInst) (e : ℕ) : Fin (side i) :=
  ⟨(height i + 1 + e) % side i, Nat.mod_lt _ (side_pos i)⟩

private def rowOf (i : HInst) (v : Row i) : Fin (side i) :=
  ⟨(1 + (finProdFinEquiv v).val) % side i, Nat.mod_lt _ (side_pos i)⟩

/-- The edges at a vertex, by their positions in the edge list. -/
private def incident (i : HInst) (v : ℕ) : List ℕ :=
  (List.range i.2.length).filter fun e => (i.2.getD e (0, 0)).1 = v ∨ (i.2.getD e (0, 0)).2 = v

/-- The x-slices of the edges at a vertex. -/
private def cols (i : HInst) (v : Fin i.1) : List (Fin (side i)) := (incident i v).map (colOf i)

private def rc (i : HInst) (r : Row i) := cols i r.1

private def scramble (i : HInst) : List (Fin 3 × Fin (side i) × Fin 3) :=
  (rows i).flatMap fun v => block (rc i v) (rowOf i v)

/-! ### Facts on the slices of a graph -/

private theorem side_big (i : HInst) : 2 * (height i + i.2.length) + 4 < side i := by
  unfold side scale budget
  omega

private theorem colOf_val (i : HInst) {e : ℕ} (he : e < i.2.length) :
    (colOf i e : ℕ) = height i + 1 + e :=
  Nat.mod_eq_of_lt (by have := side_big i; omega)

private theorem idx_lt (i : HInst) (v : Row i) : (finProdFinEquiv v).val < height i :=
  (finProdFinEquiv v).isLt

private theorem rowOf_val (i : HInst) (v : Row i) :
    (rowOf i v : ℕ) = 1 + (finProdFinEquiv v).val :=
  Nat.mod_eq_of_lt (by have := side_big i; have := idx_lt i v; omega)

private theorem mem_incident {i : HInst} {v e : ℕ} :
    e ∈ incident i v ↔ e < i.2.length ∧
      ((i.2.getD e (0, 0)).1 = v ∨ (i.2.getD e (0, 0)).2 = v) := by
  simp [incident]

private theorem cols_nodup (i : HInst) (v : Fin i.1) : (cols i v).Nodup := by
  refine ((List.nodup_range).filter _).map_on fun a ha b hb hab => ?_
  have ha' := (mem_incident.mp ha).1
  have hb' := (mem_incident.mp hb).1
  have := congrArg Fin.val hab
  rw [colOf_val i ha', colOf_val i hb'] at this
  omega

private theorem rows_sep (i : HInst) {v w : Row i} (h : v ≠ w) :
    rowOf i v ≠ rowOf i w ∧ rowOf i v ≠ (rowOf i w).rev := by
  have hb := side_big i
  have hv := idx_lt i v
  have hw := idx_lt i w
  constructor
  · intro e
    apply h
    have := congrArg Fin.val e
    rw [rowOf_val, rowOf_val] at this
    exact finProdFinEquiv.injective (Fin.ext (by omega))
  · intro e
    have := congrArg Fin.val e
    rw [Fin.val_rev, rowOf_val, rowOf_val] at this
    omega

/-- The position map of one replicated row block. -/
private def blk (i : HInst) (v : Row i) : Pos (side i) → Pos (side i) :=
  posOfs (block (rc i v) (rowOf i v))

private theorem blk_comm (i : HInst) (v w : Row i) (x : Pos (side i)) :
    blk i v (blk i w x) = blk i w (blk i v x) := by
  by_cases h : v = w
  · rw [h]
  · exact block_comm (cols_nodup i v.1) (cols_nodup i w.1) (rows_sep i h).1 (rows_sep i h).2 x

private theorem blk_invol (i : HInst) (v : Row i) (x : Pos (side i)) :
    blk i v (blk i v x) = x :=
  block_invol (cols_nodup i v.1) _ x

private theorem posOfs_flatMap {ι : Type} {n : ℕ} (l : List ι)
    (f : ι → List (Fin 3 × Fin n × Fin 3)) (x : Pos n) :
    posOfs (l.flatMap f) x = l.foldr (fun v y => posOfs (f v) y) x := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [List.flatMap_cons, posOfs_append, ih]; rfl

private theorem posOfs_scramble (i : HInst) (x : Pos (side i)) :
    posOfs (scramble i) x = G (blk i) (rows i) x :=
  posOfs_flatMap _ _ x

/-- Faces of a configuration, listed as the instance format expects. -/
private def facesOf {n : ℕ} (C : Config n) : List (List (List ℕ)) :=
  (List.finRange 6).map fun f => (List.finRange n).map fun u => (List.finRange n).map fun v =>
    C ⟨f.val / 2, by have := f.isLt; omega⟩ (f.val % 2 = 0) u v

/-- The Rubik's cube instance of a graph. -/
private def cubeOf (i : HInst) : RubiksCubeInstance :=
  (side i, facesOf (applyMoves (scramble i) (solvedConfig (side i))), budget i)

/-! ### Correctness on well-formed graphs -/

private theorem applyMove_lt {n : ℕ} (m : Fin 3 × Fin n × Fin 3) {C : Config n}
    (h : ∀ a s u v, C a s u v < 6) (a : Fin 3) (s : Bool) (u v : Fin n) :
    applyMove m C a s u v < 6 := by
  unfold applyMove
  split <;> apply h

private theorem applyMoves_lt {n : ℕ} (ms : List (Fin 3 × Fin n × Fin 3)) :
    ∀ {C : Config n}, (∀ a s u v, C a s u v < 6) → ∀ a s u v, applyMoves ms C a s u v < 6 := by
  induction ms with
  | nil => intro C h; exact h
  | cons m ms ih => intro C h; exact ih (applyMove_lt m h)

private theorem solvedConfig_lt (n : ℕ) (a : Fin 3) (s : Bool) (u v : Fin n) :
    solvedConfig n a s u v < 6 := by
  unfold solvedConfig
  have := a.isLt
  split <;> omega

private theorem getD_map_finRange {α : Type} {m : ℕ} (f : Fin m → α) (k : ℕ) (hk : k < m)
    (d : α) : ((List.finRange m).map f).getD k d = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

private theorem facesOf_getD {n : ℕ} (C : Config n) (a : Fin 3) (s : Bool) (u v : Fin n) :
    (((facesOf C).getD (2 * (a : ℕ) + if s then 0 else 1) []).getD u []).getD v 0 =
      C a s u v := by
  have ha := a.isLt
  have hf : 2 * (a : ℕ) + (if s then 0 else 1) < 6 := by split <;> omega
  simp only [facesOf]
  rw [getD_map_finRange _ _ hf, getD_map_finRange _ _ u.isLt, getD_map_finRange _ _ v.isLt]
  congr 1
  · apply Fin.ext
    simp only
    split <;> omega
  · cases s <;> simp

private theorem cubeOf_wellFormed {i : HInst} :
    WellFormed (cubeOf i) := by
  refine ⟨side_pos i, by simp [cubeOf, facesOf], ?_, scramble i, ?_⟩
  · intro face hface
    simp only [cubeOf, facesOf, List.mem_map, List.mem_finRange, true_and] at hface
    obtain ⟨f, rfl⟩ := hface
    refine ⟨by simp [cubeOf], fun row hrow => ?_⟩
    simp only [List.mem_map, List.mem_finRange, true_and] at hrow
    obtain ⟨u, rfl⟩ := hrow
    refine ⟨by simp [cubeOf], fun c hc => ?_⟩
    simp only [List.mem_map, List.mem_finRange, true_and] at hc
    obtain ⟨v, rfl⟩ := hc
    exact applyMoves_lt _ (solvedConfig_lt _) _ _ _ _
  · funext a s u v
    exact (facesOf_getD _ a s u v).symm

/-- A Hamiltonian path uses `N - 1` distinct edges. -/
private theorem le_of_feasible {i : HInst}
    (hp : HamiltonianPathUndirectedFeasible i) : i.1 ≤ i.2.length + 1 := by
  classical
  obtain ⟨p, hd, hl, -, ha⟩ := hp
  have hadj (j : ℕ) (hj : j + 1 < p.length) :
      ((p[j] : ℕ), (p[j + 1] : ℕ)) ∈ i.2 ∨ ((p[j + 1] : ℕ), (p[j] : ℕ)) ∈ i.2 :=
    ((SimpleGraph.fromRel_adj _ _ _).mp (ha j hj)).2
  let f : ℕ → ℕ × ℕ := fun j => if hj : j + 1 < p.length then
    (if ((p[j] : ℕ), (p[j + 1] : ℕ)) ∈ i.2 then ((p[j] : ℕ), (p[j + 1] : ℕ))
      else ((p[j + 1] : ℕ), (p[j] : ℕ))) else (0, 0)
  have hmem : ∀ j ∈ Finset.range (p.length - 1), f j ∈ i.2.toFinset := by
    intro j hj
    have hj' : j + 1 < p.length := by simp at hj; omega
    simp only [f, hj', dite_true, List.mem_toFinset]
    split_ifs with h
    · exact h
    · exact (hadj j hj').resolve_left h
  have hinj : Set.InjOn f (Finset.range (p.length - 1)) := by
    intro j hj k hk hjk
    have hj' : j + 1 < p.length := by simp at hj; omega
    have hk' : k + 1 < p.length := by simp at hk; omega
    have e (a b : ℕ) (ha : a < p.length) (hb : b < p.length) (h : (p[a] : ℕ) = (p[b] : ℕ)) :
        a = b := (hd.getElem_inj_iff).mp (Fin.ext h)
    simp only [f, hj', hk', dite_true] at hjk
    split_ifs at hjk <;> simp only [Prod.mk.injEq] at hjk <;> obtain ⟨h1, h2⟩ := hjk
    all_goals first
      | exact e _ _ _ _ h1
      | (have := e _ _ _ _ h1; have := e _ _ _ _ h2; omega)
  have hc := Finset.card_le_card_of_injOn f hmem hinj
  have := List.toFinset_card_le i.2
  simp only [Finset.card_range] at hc
  omega

/-! ### Completeness: a Hamiltonian path gives a short solution -/

private theorem symmDiff'_length_le_of_mem {n : ℕ} {A B : List (Fin n)} {c : Fin n}
    (hA : c ∈ A) (hB : c ∈ B) : (symmDiff' A B).length + 2 ≤ A.length + B.length := by
  unfold symmDiff'
  rw [List.length_append]
  have h1 : (A.filter fun y => decide (y ∉ B)).length < A.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨c, hA, by simp [hB]⟩
  have h2 : (B.filter fun y => decide (y ∉ A)).length < B.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨c, hB, by simp [hA]⟩
  omega

/-- Consecutive vertices of a list share a column. -/
private def Linked {ι : Type} {n : ℕ} (cols : ι → List (Fin n)) : ι → List ι → Prop
  | _, [] => True
  | v, w :: ws => (∃ c, c ∈ cols v ∧ c ∈ cols w) ∧ Linked cols w ws

private theorem sol_length_expand (i : HInst) (v : Fin i.1) (vs : List (Fin i.1))
    (prev : List (Fin (side i))) :
    (sol (rc i) (rowOf i) prev (expand i (v :: vs))).length =
      (symmDiff' prev (cols i v)).length + copies i +
        (sol (rc i) (rowOf i) (cols i v) (expand i vs)).length := by
  have same : symmDiff' (cols i v) (cols i v) = [] := by
    simp [symmDiff', List.filter_eq_nil_iff]
  have more (l : List (Fin (copies i))) :
      (sol (rc i) (rowOf i) (cols i v) (l.map (v, ·) ++ expand i vs)).length =
        l.length + (sol (rc i) (rowOf i) (cols i v) (expand i vs)).length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.cons_append, sol, List.length_append, List.length_append]
      simp only [rc, same, colMoves, List.map_nil, List.length_nil, List.length_cons] at ih ⊢
      omega
  have hl : (List.finRange (copies i)).length = copies i := by simp
  change (sol _ _ _ ((List.finRange (copies i)).map (v, ·) ++ expand i vs)).length = _
  generalize List.finRange (copies i) = l at hl ⊢
  cases l with
  | nil => simp at hl; have := copies_pos i; omega
  | cons a l =>
    simp only [List.length_cons] at hl
    rw [List.map_cons, List.cons_append, sol, List.length_append, List.length_append]
    have h := more l
    simp only [rc, expand, colMoves, List.length_map, List.length_cons, List.length_nil] at h ⊢
    omega

private theorem sol_length_linked (i : HInst) : ∀ (vs : List (Fin i.1)) (v : Fin i.1),
    Linked (cols i) v vs →
    (sol (rc i) (rowOf i) (cols i v) (expand i vs)).length + 2 * vs.length ≤
      (cols i v).length + (vs.map fun w => 2 * (cols i w).length + copies i).sum := by
  intro vs
  induction vs with
  | nil => intro v _; simp [sol, colMoves, expand]
  | cons w ws ih =>
    intro v hl
    obtain ⟨⟨c, hv, hw⟩, hl⟩ := hl
    have h1 := symmDiff'_length_le_of_mem hv hw
    have h2 := ih w hl
    rw [sol_length_expand, List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem adj_cols {i : HInst} {u w : Fin i.1} (h : (Graph i).Adj u w) :
    ∃ c, c ∈ cols i u ∧ c ∈ cols i w := by
  have key : ∀ a b : Fin i.1, ((a : ℕ), (b : ℕ)) ∈ i.2 →
      ∃ c, c ∈ cols i a ∧ c ∈ cols i b := by
    intro a b hab
    obtain ⟨e, he, hee⟩ := List.mem_iff_getElem.mp hab
    have hg : i.2.getD e (0, 0) = ((a : ℕ), (b : ℕ)) := by
      rw [List.getD_eq_getElem _ _ he, hee]
    refine ⟨colOf i e, List.mem_map.mpr ⟨e, mem_incident.mpr ⟨he, ?_⟩, rfl⟩,
      List.mem_map.mpr ⟨e, mem_incident.mpr ⟨he, ?_⟩, rfl⟩⟩ <;> (rw [hg]; simp)
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with h' | h'
  · exact key u w h'
  · obtain ⟨c, h1, h2⟩ := key w u h'
    exact ⟨c, h2, h1⟩

private theorem linked_of_path {i : HInst} : ∀ (vs : List (Fin i.1)) (v : Fin i.1),
    (∀ j (h : j + 1 < (v :: vs).length), (Graph i).Adj ((v :: vs)[j]'(Nat.lt_of_succ_lt h))
      ((v :: vs)[j + 1]'h)) → Linked (cols i) v vs := by
  intro vs
  induction vs with
  | nil => intro v _; trivial
  | cons w ws ih =>
    intro v h
    refine ⟨adj_cols (h 0 (by simp)), ih w fun j hj => ?_⟩
    have := h (j + 1) (by simpa using hj)
    simpa using this

private theorem length_filter_range (q : ℕ → Prop) [DecidablePred q] (M : ℕ) :
    ((List.range M).filter fun e => decide (q e)).length =
      ∑ e ∈ Finset.range M, if q e then 1 else 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
    by_cases h : q M <;> simp [h]

private theorem sum_cols {i : HInst} (h : HamiltonianPathUndirected.WellFormed i) :
    ((List.finRange i.1).map fun v => (cols i v).length).sum = 2 * i.2.length := by
  rw [← Fin.sum_univ_def]
  simp only [cols, List.length_map, incident]
  simp_rw [length_filter_range]
  rw [Finset.sum_comm]
  have inner : ∀ e ∈ Finset.range i.2.length, (∑ v : Fin i.1,
      if (i.2.getD e (0, 0)).1 = (v : ℕ) ∨ (i.2.getD e (0, 0)).2 = (v : ℕ) then 1 else 0) = 2 := by
    intro e he
    have he' : e < i.2.length := Finset.mem_range.mp he
    have hmem : i.2.getD e (0, 0) ∈ i.2 := by
      rw [List.getD_eq_getElem _ _ he']
      exact List.getElem_mem he'
    obtain ⟨h1, h2, h3, -⟩ := h.2.2 _ hmem
    rw [Finset.sum_boole]
    have : (Finset.univ.filter fun v : Fin i.1 =>
        (i.2.getD e (0, 0)).1 = (v : ℕ) ∨ (i.2.getD e (0, 0)).2 = (v : ℕ)) =
        {⟨_, h1⟩, ⟨_, h2⟩} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      constructor <;> rintro (h | h) <;> omega
    rw [this, Finset.card_pair (fun h' => h3 (congrArg Fin.val h'))]
    simp
  rw [Finset.sum_congr rfl inner]
  simp [mul_comm]

private theorem cubeOf_complete {i : HInst} (h : HamiltonianPathUndirected.WellFormed i)
    (hp : HamiltonianPathUndirectedFeasible i) : RubiksCubeFeasible (cubeOf i) := by
  have hM := le_of_feasible hp
  obtain ⟨p, hd, hl, hm, ha⟩ := hp
  have hperm : (List.finRange i.1).Perm p :=
    ((List.nodup_finRange _).subperm fun v _ => hm v).perm_of_length_le (by simp [hl])
  obtain ⟨v, vs, rfl⟩ : ∃ v vs, p = v :: vs := by
    cases p with
    | nil => simp at hl; exact absurd hl.symm (Nat.pos_iff_ne_zero.mp h.1)
    | cons v vs => exact ⟨v, vs, rfl⟩
  refine ⟨sol (rc i) (rowOf i) [] (expand i (v :: vs)), ?_,
    fun a s => 2 * (a : ℕ) + if s then 0 else 1, ?_, ?_⟩
  · have h1 := sol_length_linked i vs v (linked_of_path vs v ha)
    have h2 := sum_cols h
    have h3 := (hperm.map fun w => 2 * (cols i w).length + copies i).sum_eq
    have h4 : ((List.finRange i.1).map fun w => 2 * (cols i w).length + copies i).sum =
        2 * ((List.finRange i.1).map fun v => (cols i v).length).sum + height i := by
      rw [List.sum_map_add, List.sum_map_mul_left]
      simp [List.map_const', List.sum_replicate, height]
    simp only [List.map_cons, List.sum_cons] at h3
    simp only [List.length_cons] at hl
    have h5 : symmDiff' [] (cols i v) = cols i v := by simp [symmDiff']
    change (sol (rc i) (rowOf i) [] (expand i (v :: vs))).length ≤ budget i
    rw [sol_length_expand, h5]
    unfold budget
    omega
  · rintro ⟨a, s⟩ ⟨a', s'⟩ hh
    simp only at hh
    have := a.isLt
    have := a'.isLt
    cases s <;> cases s' <;> simp only [Bool.false_eq_true, ↓reduceIte] at hh <;>
      first
        | (simp only [Prod.mk.injEq, and_true]; exact Fin.ext (by omega))
        | omega
  · intro a s u w
    rw [applyMoves_eq]
    have hc : ∀ y : Pos (side i), colourAt (config (cubeOf i)) y =
        colourAt (solvedConfig (side i)) (posOfs (scramble i) y) := by
      rintro ⟨a', s', u', v'⟩
      rw [← applyMoves_eq]
      exact facesOf_getD _ a' s' u' v'
    have key : ∀ x : Pos (side i),
        posOfs (scramble i) (posOfs (sol (rc i) (rowOf i) [] (expand i (v :: vs))) x) = x := by
      intro x
      have hrc : ∀ r, (rc i r).Nodup := fun r => cols_nodup i r.1
      rw [posOfs_sol hrc _ [] List.nodup_nil, posOfs_scramble]
      have hcx : ∀ y : Pos (side i), cx [] y = y := fun y => by simp [cx]
      have he : (rows i).Perm (expand i (v :: vs)) := hperm.flatMap_right _
      rw [hcx, G_perm (blk_comm i) he]
      exact G_G (blk_comm i) (blk_invol i) _ _
    exact (hc _).trans ((congrArg (colourAt (solvedConfig (side i))) (key (a, s, u, w))).trans rfl)

/-! ### The scramble on natural-number coordinates -/

private abbrev NPos := ℕ × Bool × ℕ × ℕ

private def toN {n : ℕ} (x : Pos n) : NPos := (x.1, x.2.1, x.2.2.1, x.2.2.2)

private def ncub (n : ℕ) (x : NPos) (c : ℕ) : ℕ :=
  if c = x.1 then (if x.2.1 then n - 1 else 0) else if c = (x.1 + 1) % 3 then x.2.2.1 else x.2.2.2

private def nhalf (n b : ℕ) (x : NPos) : NPos :=
  (x.1, if x.1 = b then x.2.1 else !x.2.1,
    if (x.1 + 1) % 3 = b then ncub n x ((x.1 + 1) % 3) else n - 1 - ncub n x ((x.1 + 1) % 3),
    if (x.1 + 2) % 3 = b then ncub n x ((x.1 + 2) % 3) else n - 1 - ncub n x ((x.1 + 2) % 3))

private def nhs (n b j : ℕ) (x : NPos) : NPos := if ncub n x b = j then nhalf n b x else x

private def ncx (n : ℕ) (js : List ℕ) (x : NPos) : NPos :=
  if ncub n x 0 ∈ js then nhalf n 0 x else x

private def nblk (n : ℕ) (js : List ℕ) (r : ℕ) (x : NPos) : NPos :=
  ncx n js (nhs n 1 r (ncx n js x))

private theorem ncub_toN {n : ℕ} (x : Pos n) (c : Fin 3) : ncub n (toN x) c = (cub x c : ℕ) := by
  obtain ⟨a, s, u, v⟩ := x
  fin_cases a <;> fin_cases c <;> simp [ncub, toN, cub, stickerCubie] <;> cases s <;> rfl

private theorem toN_halfPos {n : ℕ} (b : Fin 3) (x : Pos n) :
    toN (halfPos b x) = nhalf n b (toN x) := by
  obtain ⟨a, s, u, v⟩ := x
  fin_cases a <;> fin_cases b <;> simp [halfPos, nhalf, ncub, toN, stickerCubie, Fin.val_rev] <;>
    omega

private theorem toN_hs {n : ℕ} (b : Fin 3) (j : Fin n) (x : Pos n) :
    toN (hs b j x) = nhs n b j (toN x) := by
  unfold hs nhs
  rw [ncub_toN]
  by_cases h : cub x b = j
  · simp [h, toN_halfPos]
  · have h' : (cub x b : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [h, h']

private theorem toN_cx {n : ℕ} (js : List (Fin n)) (x : Pos n) :
    toN (cx js x) = ncx n (js.map Fin.val) (toN x) := by
  unfold cx ncx
  have e := ncub_toN x 0
  simp only [Fin.val_zero] at e
  rw [e]
  by_cases h : cub x 0 ∈ js
  · have h' : (cub x 0 : ℕ) ∈ js.map Fin.val := List.mem_map_of_mem h
    simp only [h, h', ↓reduceIte, toN_halfPos]
    rfl
  · have h' : (cub x 0 : ℕ) ∉ js.map Fin.val := by
      simp only [List.mem_map, not_exists, not_and]
      exact fun j hj e => h (Fin.ext e ▸ hj)
    simp [h, h']

private def ncols (i : HInst) (v : ℕ) : List ℕ :=
  (incident i v).map fun e => (height i + 1 + e) % side i

private theorem toN_blk (i : HInst) (v : Row i) (x : Pos (side i)) :
    toN (blk i v x) =
      nblk (side i) (ncols i v.1) ((1 + (finProdFinEquiv v).val) % side i) (toN x) := by
  unfold blk rc
  rw [posOfs_block (cols_nodup i v.1), toN_cx, toN_hs, toN_cx]
  have h1 : (cols i v.1).map Fin.val = ncols i v.1 := by
    simp [cols, ncols, colOf, List.map_map, Function.comp_def]
  rw [h1]
  rfl

private theorem blk_fix_of_row (i : HInst) {u v : Row i} (huv : u ≠ v) (x : Pos (side i))
    (hx : cub x 1 = rowOf i v ∨ cub x 1 = (rowOf i v).rev) : blk i u x = x := by
  have hs := rows_sep i huv
  apply block_fix (cols_nodup i u.1)
  · rcases hx with h | h <;> rw [h]
    · exact fun e => hs.1 e.symm
    · exact fun e => hs.2 (by rw [← e])
  · rcases hx with h | h <;> rw [h]
    · exact fun e => hs.2 (by rw [e, Fin.rev_rev])
    · exact fun e => hs.1 (Fin.rev_injective e).symm

private theorem blk_row (i : HInst) (v : Row i) (x : Pos (side i))
    (hx : cub x 1 = rowOf i v ∨ cub x 1 = (rowOf i v).rev) :
    cub (blk i v x) 1 = rowOf i v ∨ cub (blk i v x) 1 = (rowOf i v).rev := by
  unfold blk rc
  rcases cub_block (cols_nodup i v.1) (rowOf i v) x with h | h <;> rw [h] <;>
    rcases hx with h' | h' <;> rw [h'] <;> simp

private theorem G_blk_of_mem (i : HInst) {l : List (Row i)} (hl : l.Nodup) {v : Row i}
    (hv : v ∈ l) (x : Pos (side i)) (hx : cub x 1 = rowOf i v ∨ cub x 1 = (rowOf i v).rev) :
    G (blk i) l x = blk i v x := by
  induction l with
  | nil => simp at hv
  | cons w l ih =>
    rw [List.nodup_cons] at hl
    change blk i w (G (blk i) l x) = _
    by_cases hvw : v = w
    · subst hvw
      have : G (blk i) l x = x := by
        clear ih
        induction l with
        | nil => rfl
        | cons u l ih' =>
          change blk i u (G (blk i) l x) = x
          have hu : u ≠ v := fun e => hl.1 (e ▸ List.mem_cons_self ..)
          rw [ih' ⟨fun h => hl.1 (List.mem_cons_of_mem _ h), (List.nodup_cons.mp hl.2).2⟩
            (List.mem_cons_self ..), blk_fix_of_row i hu x hx]
      rw [this]
    · have hv' : v ∈ l := (List.mem_cons.mp hv).resolve_left hvw
      rw [ih hl.2 hv', blk_fix_of_row i (Ne.symm hvw) _ (blk_row i v x hx)]

private theorem G_blk_of_not (i : HInst) (l : List (Row i)) (x : Pos (side i))
    (hx : ∀ v ∈ l, cub x 1 ≠ rowOf i v ∧ cub x 1 ≠ (rowOf i v).rev) : G (blk i) l x = x := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    change blk i w (G (blk i) l x) = x
    rw [ih fun v hv => hx v (List.mem_cons_of_mem _ hv)]
    exact block_fix (cols_nodup i w.1) _ x (hx w (List.mem_cons_self ..)).1
      (hx w (List.mem_cons_self ..)).2

/-- Whether a y-coordinate lies in the row pair of some vertex. -/
private def nrowHit (i : HInst) (Y : ℕ) : Bool :=
  decide ((1 ≤ Y ∧ Y ≤ height i) ∨ (1 ≤ side i - 1 - Y ∧ side i - 1 - Y ≤ height i))

/-- The zero-based row index of a y-coordinate in a row pair. -/
private def nrowIdx (i : HInst) (Y : ℕ) : ℕ :=
  if 1 ≤ Y ∧ Y ≤ height i then Y - 1 else side i - 2 - Y

/-- The scramble on natural-number coordinates: only the block of the sticker's row acts. -/
private def nscr (i : HInst) (x : NPos) : NPos :=
  if nrowHit i (ncub (side i) x 1) then
    nblk (side i) (ncols i (nrowIdx i (ncub (side i) x 1) / copies i))
      ((1 + nrowIdx i (ncub (side i) x 1)) % side i) x
  else x

private theorem toN_scramble (i : HInst) (x : Pos (side i)) :
    toN (posOfs (scramble i) x) = nscr i (toN x) := by
  rw [posOfs_scramble]
  have hY : ncub (side i) (toN x) 1 = (cub x 1 : ℕ) := ncub_toN x 1
  have hb := side_big i
  have hYn := (cub x 1).isLt
  unfold nscr
  rw [hY]
  by_cases hit : nrowHit i (cub x 1 : ℕ) = true
  · rw [ite_eq_left hit]
    have hlt : nrowIdx i (cub x 1 : ℕ) < height i := by
      unfold nrowHit at hit
      unfold nrowIdx
      simp only [decide_eq_true_eq] at hit
      split_ifs <;> omega
    let k : Fin (i.1 * copies i) := ⟨_, hlt⟩
    let v : Row i := finProdFinEquiv.symm k
    have he : finProdFinEquiv v = k := finProdFinEquiv.apply_symm_apply k
    have hx : cub x 1 = rowOf i v ∨ cub x 1 = (rowOf i v).rev := by
      unfold nrowHit at hit
      simp only [decide_eq_true_eq] at hit
      by_cases hA : 1 ≤ (cub x 1 : ℕ) ∧ (cub x 1 : ℕ) ≤ height i
      · left
        apply Fin.ext
        rw [rowOf_val, he]
        simp only [k, nrowIdx, hA, and_self, ↓reduceIte]
        omega
      · right
        apply Fin.ext
        rw [Fin.val_rev, rowOf_val, he]
        simp only [k, nrowIdx, hA, ↓reduceIte]
        omega
    rw [G_blk_of_mem i (rows_nodup i) (rows_mem i v) x hx, toN_blk, he]
    rfl
  · rw [ite_eq_right hit]
    congr 1
    apply G_blk_of_not
    intro v _
    have hv := idx_lt i v
    constructor
    · intro e
      apply hit
      have := congrArg Fin.val e
      rw [rowOf_val] at this
      simp only [nrowHit, decide_eq_true_eq]
      omega
    · intro e
      apply hit
      have := congrArg Fin.val e
      rw [Fin.val_rev, rowOf_val] at this
      simp only [nrowHit, decide_eq_true_eq]
      omega

/-- The colour of a sticker of the scrambled cube, on natural-number coordinates. -/
private def ncolour (i : HInst) (f u w : ℕ) : ℕ :=
  2 * (nscr i (f / 2, decide (f % 2 = 0), u, w)).1 +
    if (nscr i (f / 2, decide (f % 2 = 0), u, w)).2.1 then 0 else 1

/-- The faces of the scrambled cube, on natural-number coordinates. -/
private def nfaces (i : HInst) : List (List (List ℕ)) :=
  (List.range 6).map fun f => (List.range (side i)).map fun u =>
    (List.range (side i)).map fun w => ncolour i f u w

private theorem map_finRange_eq {α : Type} {m : ℕ} (f : Fin m → α) (g : ℕ → α)
    (h : ∀ k : Fin m, f k = g k) : (List.finRange m).map f = (List.range m).map g := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  exact List.map_congr_left fun k _ => h k

private theorem facesOf_scramble (i : HInst) :
    facesOf (applyMoves (scramble i) (solvedConfig (side i))) = nfaces i := by
  unfold facesOf nfaces
  refine map_finRange_eq _ _ fun f => map_finRange_eq _ _ fun u => map_finRange_eq _ _ fun w => ?_
  rw [applyMoves_eq]
  have e := toN_scramble i (⟨(f : ℕ) / 2, by have := f.isLt; omega⟩, decide ((f : ℕ) % 2 = 0), u, w)
  simp only [toN] at e
  unfold ncolour
  rw [← e]
  rfl

/-! ### Raw polynomial time of the scramble -/

section Raw

open PolyRaw

variable {α : Type} [BitstringEncoding α]

private theorem pr_eq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) := comp (pair hf hg) natEq

private theorem pr_lt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) := comp (pair hf hg) natLt

private theorem pr_le {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a ≤ g a)) :=
  ((boolOp (fun x _ => !x) (pr_lt hg hf) (pr_lt hg hf))).congr fun a => by
    by_cases h : f a ≤ g a
    · have : ¬ g a < f a := Nat.not_lt.mpr h
      simp [h, this]
    · have : g a < f a := Nat.lt_of_not_le h
      simp [h, this]

private theorem pr_mod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a % g a) := comp (pair hf hg) BinaryNatArith.natMod_raw

private theorem pr_ite {P : α → Prop} [DecidablePred P] {β : Type} [BitstringEncoding β]
    {f g : α → β} (hP : PolyRaw (fun a => decide (P a))) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => if P a then f a else g a) :=
  (PolyRaw.ite hP hf hg).congr fun a => by simp only [decide_eq_true_eq]

private theorem pr_and {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : PolyRaw (fun a => decide (P a))) (hQ : PolyRaw (fun a => decide (Q a))) :
    PolyRaw (fun a => decide (P a ∧ Q a)) :=
  (boolOp (· && ·) hP hQ).congr fun a => by simp

private theorem pr_or {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : PolyRaw (fun a => decide (P a))) (hQ : PolyRaw (fun a => decide (Q a))) :
    PolyRaw (fun a => decide (P a ∨ Q a)) :=
  (boolOp (· || ·) hP hQ).congr fun a => by simp

private theorem pr_c (c : ℕ) : PolyRaw (fun _ : α => c) := const c

private theorem pr_any {δ : Type} [BitstringEncoding δ] {h : α → List δ} {P : α → δ → Prop}
    [∀ a d, Decidable (P a d)] (hh : PolyRaw h)
    (hP : PolyRaw (fun p : α × δ => decide (P p.1 p.2))) :
    PolyRaw (fun a => decide (∃ d ∈ h a, P a d)) := by
  have hl := (listFlatMap (f := fun a d => if P a d then [0] else []) hh
    (pr_ite hP (singleton (const 0)) nil)).comp PolyRaw.length
  refine (pr_lt (pr_c 0) hl).congr fun a => ?_
  rw [decide_eq_decide, List.length_pos_iff_exists_mem]
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨_, d, hd, hm⟩
    refine ⟨d, hd, ?_⟩
    by_contra h
    simp [h] at hm
  · rintro ⟨d, hd, h⟩
    exact ⟨0, d, hd, by simp [h]⟩

private theorem pr_all {δ : Type} [BitstringEncoding δ] {h : α → List δ} {P : α → δ → Prop}
    [∀ a d, Decidable (P a d)] (hh : PolyRaw h)
    (hP : PolyRaw (fun p : α × δ => decide (P p.1 p.2))) :
    PolyRaw (fun a => decide (∀ d ∈ h a, P a d)) := by
  have hn : PolyRaw (fun p : α × δ => decide (¬ P p.1 p.2)) :=
    (boolOp (fun x _ => !x) hP hP).congr fun p => by simp
  have hA := pr_any (P := fun a d => ¬ P a d) hh hn
  refine (boolOp (fun x _ => !x) hA hA).congr fun a => ?_
  by_cases h' : ∀ d ∈ h a, P a d
  · have : ¬ ∃ d ∈ h a, ¬ P a d := fun ⟨d, hd, hn⟩ => hn (h' d hd)
    simp only [this, decide_false, Bool.not_false]
    exact (decide_eq_true h').symm
  · have : ∃ d ∈ h a, ¬ P a d := by
      by_contra hc
      exact h' fun d hd => by_contra fun hn => hc ⟨d, hd, hn⟩
    simp only [this, decide_true, Bool.not_true]
    exact (decide_eq_false h').symm

end Raw

private theorem pr_ncub (c : ℕ) : PolyRaw (fun p : ℕ × NPos => ncub p.1 p.2 c) := by
  have ha : PolyRaw (fun p : ℕ × NPos => p.2.1) := PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hs : PolyRaw (fun p : ℕ × NPos => p.2.2.1) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.fst
  have hu : PolyRaw (fun p : ℕ × NPos => p.2.2.2.1) :=
    PolyRaw.comp (PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.snd) PolyRaw.fst
  have hv : PolyRaw (fun p : ℕ × NPos => p.2.2.2.2) :=
    PolyRaw.comp (PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.snd) PolyRaw.snd
  have hn : PolyRaw (fun p : ℕ × NPos => p.1) := PolyRaw.fst
  unfold ncub
  refine pr_ite (pr_eq (pr_c c) ha) (PolyRaw.ite hs (PolyRaw.natSub hn (pr_c 1)) (pr_c 0))
    (pr_ite (pr_eq (pr_c c) (pr_mod (PolyRaw.natAdd ha (pr_c 1)) (pr_c 3))) hu hv)

private theorem pr_nhalf (b : ℕ) : PolyRaw (fun p : ℕ × NPos => nhalf p.1 b p.2) := by
  have ha : PolyRaw (fun p : ℕ × NPos => p.2.1) := PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hs : PolyRaw (fun p : ℕ × NPos => p.2.2.1) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.fst
  have hn : PolyRaw (fun p : ℕ × NPos => p.1) := PolyRaw.fst
  have hc : ∀ k : ℕ, PolyRaw (fun p : ℕ × NPos => if (p.2.1 + k) % 3 = b then
      ncub p.1 p.2 ((p.2.1 + k) % 3) else p.1 - 1 - ncub p.1 p.2 ((p.2.1 + k) % 3)) := by
    intro k
    have hm : PolyRaw (fun p : ℕ × NPos => (p.2.1 + k) % 3) :=
      pr_mod (PolyRaw.natAdd ha (pr_c k)) (pr_c 3)
    -- `ncub` at a computed axis: choose among the three constant axes
    have hq : PolyRaw (fun p : ℕ × NPos => ncub p.1 p.2 ((p.2.1 + k) % 3)) := by
      refine (pr_ite (pr_eq hm (pr_c 0)) (pr_ncub 0)
        (pr_ite (pr_eq hm (pr_c 1)) (pr_ncub 1) (pr_ncub 2))).congr fun p => ?_
      have : (p.2.1 + k) % 3 < 3 := Nat.mod_lt _ (by norm_num)
      split_ifs with h0 h1
      · rw [h0]
      · rw [h1]
      · rw [show (p.2.1 + k) % 3 = 2 by omega]
    exact pr_ite (pr_eq hm (pr_c b)) hq (PolyRaw.natSub (PolyRaw.natSub hn (pr_c 1)) hq)
  unfold nhalf
  exact PolyRaw.pair ha (PolyRaw.pair (pr_ite (pr_eq ha (pr_c b)) hs
    (PolyRaw.boolOp (fun x _ => !x) hs hs)) (PolyRaw.pair (hc 1) (hc 2)))

private theorem pr_nhs (b : ℕ) : PolyRaw (fun p : ℕ × ℕ × NPos => nhs p.1 b p.2.1 p.2.2) := by
  have hx : PolyRaw (fun p : ℕ × ℕ × NPos => (p.1, p.2.2)) :=
    PolyRaw.pair PolyRaw.fst (PolyRaw.comp PolyRaw.snd PolyRaw.snd)
  unfold nhs
  exact pr_ite (pr_eq (hx.comp (pr_ncub b)) (PolyRaw.comp PolyRaw.snd PolyRaw.fst))
    (hx.comp (pr_nhalf b)) (PolyRaw.comp PolyRaw.snd PolyRaw.snd)

private theorem pr_ncx : PolyRaw (fun p : ℕ × List ℕ × NPos => ncx p.1 p.2.1 p.2.2) := by
  have hx : PolyRaw (fun p : ℕ × List ℕ × NPos => (p.1, p.2.2)) :=
    PolyRaw.pair PolyRaw.fst (PolyRaw.comp PolyRaw.snd PolyRaw.snd)
  have hmem : PolyRaw (fun p : ℕ × List ℕ × NPos => decide (ncub p.1 p.2.2 0 ∈ p.2.1)) := by
    have := pr_any (h := fun p : ℕ × List ℕ × NPos => p.2.1)
      (P := fun p j => j = ncub p.1 p.2.2 0) (PolyRaw.comp PolyRaw.snd PolyRaw.fst)
      (pr_eq PolyRaw.snd ((PolyRaw.comp PolyRaw.fst hx).comp (pr_ncub 0)))
    exact this.congr fun p => by simp
  unfold ncx
  exact pr_ite hmem (hx.comp (pr_nhalf 0)) (PolyRaw.comp PolyRaw.snd PolyRaw.snd)

private theorem pr_nblk : PolyRaw (fun p : ℕ × List ℕ × ℕ × NPos =>
    nblk p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hn : PolyRaw (fun p : ℕ × List ℕ × ℕ × NPos => p.1) := PolyRaw.fst
  have hj : PolyRaw (fun p : ℕ × List ℕ × ℕ × NPos => p.2.1) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hr : PolyRaw (fun p : ℕ × List ℕ × ℕ × NPos => p.2.2.1) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.fst
  have hx : PolyRaw (fun p : ℕ × List ℕ × ℕ × NPos => p.2.2.2) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.snd
  have h1 := (PolyRaw.pair hn (PolyRaw.pair hj hx)).comp pr_ncx
  have h2 := (PolyRaw.pair hn (PolyRaw.pair hr h1)).comp (pr_nhs 1)
  exact (PolyRaw.pair hn (PolyRaw.pair hj h2)).comp pr_ncx

private theorem pr_getD : PolyRaw (fun p : List (ℕ × ℕ) × ℕ => p.1.getD p.2 (0, 0)) := by
  have hf : PolyRaw (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2) := PolyRaw.snd
  have h := PolyRaw.foldl hf Polynomial.X (fun c l => by
    change (bitEncode (l.foldl (fun _ a => a) c)).length ≤ _
    have : (bitEncode (l.foldl (fun _ a => a) c)).length ≤
        (bitEncode c).length + (bitEncode l).length := by
      induction l generalizing c with
      | nil => simp
      | cons a l ih =>
        simp only [List.foldl_cons]
        refine (ih a).trans ?_
        rw [PolyRaw.encode_cons, List.length_append, length_delimit]
        omega
    rw [PolyRaw.encode_pair c l, List.length_append, length_delimit, Polynomial.eval_X]
    omega)
  refine ((PolyRaw.pair (PolyRaw.const (0, 0)) PolyRaw.dropTakeOne).comp h).congr fun p => ?_
  obtain ⟨l, e⟩ := p
  simp only
  by_cases he : e < l.length
  · rw [List.drop_eq_getElem_cons he, List.getD_eq_getElem _ _ he]
    rfl
  · rw [List.drop_eq_nil_of_le (by omega), List.getD_eq_default _ _ (by omega)]
    rfl

private theorem filter_eq_flatMap {δ : Type} (q : δ → Bool) (l : List δ) :
    l.filter q = l.flatMap fun e => if q e then [e] else [] := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : q a <;> simp [h, ih]

private theorem pr_incident : PolyRaw (fun p : HInst × ℕ => incident p.1 p.2) := by
  have hE : PolyRaw (fun p : HInst × ℕ => p.1.2) := PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have hR : PolyRaw (fun p : HInst × ℕ => List.range p.1.2.length) :=
    hE.comp PolyRaw.rangeLength
  have hg : PolyRaw (fun q : (HInst × ℕ) × ℕ => q.1.1.2.getD q.2 (0, 0)) :=
    (PolyRaw.pair (PolyRaw.comp PolyRaw.fst hE) PolyRaw.snd).comp pr_getD
  have hv : PolyRaw (fun q : (HInst × ℕ) × ℕ => q.1.2) := PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have ht : PolyRaw (fun q : (HInst × ℕ) × ℕ => decide ((q.1.1.2.getD q.2 (0, 0)).1 = q.1.2 ∨
      (q.1.1.2.getD q.2 (0, 0)).2 = q.1.2)) :=
    pr_or (pr_eq (hg.comp PolyRaw.fst) hv) (pr_eq (hg.comp PolyRaw.snd) hv)
  refine (PolyRaw.listFlatMap (f := fun p e => if (p.1.2.getD e (0, 0)).1 = p.2 ∨
      (p.1.2.getD e (0, 0)).2 = p.2 then [e] else []) hR
    (pr_ite ht (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr fun p => ?_
  unfold incident
  rw [filter_eq_flatMap]
  simp

private theorem pr_copies : PolyRaw (fun i : HInst => copies i) :=
  PolyRaw.natAdd (PolyRaw.natMul (pr_c 4) (PolyRaw.comp PolyRaw.snd PolyRaw.length)) (pr_c 3)

private theorem pr_height : PolyRaw (fun i : HInst => height i) :=
  PolyRaw.natMul PolyRaw.fst pr_copies

private theorem pr_scale : PolyRaw (fun i : HInst => scale i) :=
  PolyRaw.natAdd pr_height (PolyRaw.comp PolyRaw.snd PolyRaw.length)

private theorem pr_budget : PolyRaw (fun i : HInst => budget i) :=
  PolyRaw.natAdd pr_height (PolyRaw.natMul (pr_c 2) (PolyRaw.natSub (PolyRaw.natAdd
    (PolyRaw.natMul (pr_c 2) (PolyRaw.comp PolyRaw.snd PolyRaw.length)) (pr_c 1)) PolyRaw.fst))

private theorem pr_side : PolyRaw (fun i : HInst => side i) :=
  PolyRaw.natAdd (PolyRaw.natMul (pr_c 8) (PolyRaw.natAdd pr_budget
    (PolyRaw.natMul (pr_c 4) pr_scale))) (pr_c 8)

private theorem pr_map_mod (g h : HInst → ℕ) (hg : PolyRaw g) (hh' : PolyRaw h) :
    PolyRaw (fun p : HInst × ℕ => (incident p.1 p.2).map fun e => (h p.1 + 1 + e) % g p.1) := by
  have hn : PolyRaw (fun q : (HInst × ℕ) × ℕ => g q.1.1) :=
    (PolyRaw.comp PolyRaw.fst PolyRaw.fst).comp hg
  have hh : PolyRaw (fun q : (HInst × ℕ) × ℕ => h q.1.1) :=
    (PolyRaw.comp PolyRaw.fst PolyRaw.fst).comp hh'
  have hm : PolyRaw (fun q : (HInst × ℕ) × ℕ => (h q.1.1 + 1 + q.2) % g q.1.1) :=
    pr_mod (PolyRaw.natAdd (PolyRaw.natAdd hh (pr_c 1)) PolyRaw.snd) hn
  exact PolyRaw.listMap (f := fun p e => (h p.1 + 1 + e) % g p.1) pr_incident hm

private theorem pr_ncols : PolyRaw (fun p : HInst × ℕ => ncols p.1 p.2) :=
  pr_map_mod side height pr_side pr_height

private theorem pr_nscr : PolyRaw (fun p : HInst × NPos => nscr p.1 p.2) := by
  have hn : PolyRaw (fun p : HInst × NPos => side p.1) := PolyRaw.fst.comp pr_side
  have hN : PolyRaw (fun p : HInst × NPos => height p.1) := PolyRaw.fst.comp pr_height
  have hY : PolyRaw (fun p : HInst × NPos => ncub (side p.1) p.2 1) :=
    (PolyRaw.pair hn PolyRaw.snd).comp (pr_ncub 1)
  have hZ : PolyRaw (fun p : HInst × NPos => side p.1 - 1 - ncub (side p.1) p.2 1) :=
    PolyRaw.natSub (PolyRaw.natSub hn (pr_c 1)) hY
  have hA : PolyRaw (fun p : HInst × NPos => decide (1 ≤ ncub (side p.1) p.2 1 ∧
      ncub (side p.1) p.2 1 ≤ height p.1)) := pr_and (pr_le (pr_c 1) hY) (pr_le hY hN)
  have hhit : PolyRaw (fun p : HInst × NPos => nrowHit p.1 (ncub (side p.1) p.2 1)) :=
    (pr_or hA (pr_and (pr_le (pr_c 1) hZ) (pr_le hZ hN))).congr fun p => rfl
  have hk : PolyRaw (fun p : HInst × NPos => nrowIdx p.1 (ncub (side p.1) p.2 1)) :=
    (pr_ite hA (PolyRaw.natSub hY (pr_c 1))
      (PolyRaw.natSub (PolyRaw.natSub hn (pr_c 2)) hY)).congr fun p => rfl
  have hd := PolyRaw.natDiv hk (PolyRaw.fst.comp pr_copies)
  have hb := (PolyRaw.pair hn (PolyRaw.pair ((PolyRaw.pair PolyRaw.fst hd).comp pr_ncols)
    (PolyRaw.pair (pr_mod (PolyRaw.natAdd (pr_c 1) hk) hn) PolyRaw.snd))).comp pr_nblk
  exact (PolyRaw.ite hhit hb PolyRaw.snd).congr fun p => rfl

private theorem pr_ncolour : PolyRaw (fun t : HInst × ℕ × ℕ × ℕ =>
    ncolour t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  have hf : PolyRaw (fun t : HInst × ℕ × ℕ × ℕ => t.2.1) := PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hx : PolyRaw (fun t : HInst × ℕ × ℕ × ℕ =>
      ((t.2.1 / 2, decide (t.2.1 % 2 = 0), t.2.2.1, t.2.2.2) : NPos)) :=
    PolyRaw.pair (PolyRaw.natDiv hf (pr_c 2)) (PolyRaw.pair (pr_eq (pr_mod hf (pr_c 2)) (pr_c 0))
      (PolyRaw.comp PolyRaw.snd PolyRaw.snd))
  have hy := (PolyRaw.pair PolyRaw.fst hx).comp pr_nscr
  unfold ncolour
  exact PolyRaw.natAdd (PolyRaw.natMul (pr_c 2) (hy.comp PolyRaw.fst))
    (PolyRaw.ite (hy.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst)) (pr_c 0) (pr_c 1))

/-- The graph with its vertex count cut down to one more than its number of edges. -/
private def clamp (i : HInst) : HInst := (min i.1 (i.2.length + 1), i.2)

/-- The cube of the clamped graph, on natural-number coordinates. -/
private def ncube (i : HInst) : RubiksCubeInstance :=
  (side (clamp i), nfaces (clamp i), budget (clamp i))

private theorem cubeOf_eq_ncube {i : HInst} (h : i.1 ≤ i.2.length + 1) : cubeOf i = ncube i := by
  have : clamp i = i := by simp [clamp, Nat.min_eq_left h]
  rw [ncube, this, cubeOf, facesOf_scramble]

private theorem len_fst_le {β γ : Type} [BitstringEncoding β] [BitstringEncoding γ] (p : β × γ) :
    (bitEncode p.1).length ≤ (bitEncode p).length := by
  rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  omega

private theorem side_clamp_le (i : HInst) :
    side (clamp i) ≤ (Polynomial.C 8 * ((Polynomial.X + Polynomial.C 1) *
      (Polynomial.C 4 * Polynomial.X + Polynomial.C 3) +
      Polynomial.C 2 * (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) +
      Polynomial.C 4 * ((Polynomial.X + Polynomial.C 1) *
        (Polynomial.C 4 * Polynomial.X + Polynomial.C 3) + Polynomial.X)) +
      Polynomial.C 8 : Polynomial ℕ).eval (bitEncode i).length := by
  have h1 := PolyRaw.length_le_encode_list i.2
  have h2 : (bitEncode i.2).length ≤ (bitEncode i).length := by
    rw [PolyRaw.encode_prod, List.length_append]
    omega
  have h3 : min i.1 (i.2.length + 1) ≤ i.2.length + 1 := Nat.min_le_right _ _
  have ht : height (clamp i) ≤ ((bitEncode i).length + 1) * (4 * (bitEncode i).length + 3) := by
    unfold height copies clamp
    exact Nat.mul_le_mul (by simp only; omega) (by simp only; omega)
  simp only [side, budget, scale, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  have : (clamp i).2.length = i.2.length := rfl
  omega

private theorem pr_clamp : PolyRaw clamp :=
  PolyRaw.pair ((pr_ite (pr_lt PolyRaw.fst (PolyRaw.natAdd (PolyRaw.comp PolyRaw.snd
    PolyRaw.length) (pr_c 1))) PolyRaw.fst (PolyRaw.natAdd (PolyRaw.comp PolyRaw.snd
      PolyRaw.length) (pr_c 1))).congr fun i => by
        simp only [min_def]
        split_ifs <;> omega) PolyRaw.snd

private theorem pr_grid {c : HInst → HInst} {g : HInst → ℕ} {col : HInst × ℕ × ℕ × ℕ → ℕ}
    (hc : PolyRaw c) (hg : PolyRaw g) (hcol : PolyRaw col) (r : Polynomial ℕ)
    (hr : ∀ i, g i ≤ r.eval (bitEncode i).length) :
    PolyRaw (fun i => (List.range 6).map fun f => (List.range (g i)).map fun u =>
      (List.range (g i)).map fun w => col (c i, f, u, w)) := by
  have hc3 : PolyRaw (fun t : ((HInst × ℕ) × ℕ) × ℕ => col (c t.1.1.1, t.1.1.2, t.1.2, t.2)) :=
    (PolyRaw.pair ((PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.fst).comp hc)
      (PolyRaw.pair (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd)
        (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.snd))).comp hcol
  have hr3 : PolyRaw (fun q : (HInst × ℕ) × ℕ => List.range (g q.1.1)) :=
    PolyRaw.range ((PolyRaw.comp PolyRaw.fst PolyRaw.fst).comp hg) r fun q =>
      (hr q.1.1).trans (MetaMathlibExt.TM2Composition.eval_mono _
        ((len_fst_le q.1).trans (len_fst_le q)))
  have hl3 := PolyRaw.listMap (f := fun q w => col (c q.1.1, q.1.2, q.2, w)) hr3 hc3
  have hr2 : PolyRaw (fun p : HInst × ℕ => List.range (g p.1)) :=
    PolyRaw.range (PolyRaw.fst.comp hg) r fun p =>
      (hr p.1).trans (MetaMathlibExt.TM2Composition.eval_mono _ (len_fst_le p))
  have hl2 := PolyRaw.listMap (f := fun p u =>
    (List.range (g p.1)).map fun w => col (c p.1, p.2, u, w)) hr2 hl3
  exact PolyRaw.listMap (h := fun _ : HInst => List.range 6) (f := fun i f =>
    (List.range (g i)).map fun u => (List.range (g i)).map fun w => col (c i, f, u, w))
    (PolyRaw.const _) hl2

private theorem pr_nfaces_clamp : PolyRaw (fun i : HInst => nfaces (clamp i)) :=
  (pr_grid (c := clamp) (g := fun i => side (clamp i))
    (col := fun t => ncolour t.1 t.2.1 t.2.2.1 t.2.2.2) pr_clamp (pr_clamp.comp pr_side)
    pr_ncolour _ side_clamp_le).congr fun _ => rfl

private theorem pr_ncube : PolyRaw ncube :=
  PolyRaw.pair (pr_clamp.comp pr_side) (PolyRaw.pair pr_nfaces_clamp (pr_clamp.comp pr_budget))

private theorem pr_not {α : Type} [BitstringEncoding α] {P : α → Prop} [DecidablePred P]
    (hP : PolyRaw (fun a => decide (P a))) : PolyRaw (fun a => decide (¬ P a)) :=
  (PolyRaw.boolOp (fun x _ => !x) hP hP).congr fun a => by simp

private theorem pr_pairEq : PolyRaw (fun q : (ℕ × ℕ) × (ℕ × ℕ) => decide (q.1 = q.2)) :=
  (pr_and (pr_eq (PolyRaw.comp PolyRaw.fst PolyRaw.fst) (PolyRaw.comp PolyRaw.snd PolyRaw.fst))
    (pr_eq (PolyRaw.comp PolyRaw.fst PolyRaw.snd)
      (PolyRaw.comp PolyRaw.snd PolyRaw.snd))).congr fun q => by
    rw [decide_eq_decide, Prod.ext_iff]

/-- Well-formedness of a graph with at most one vertex more than edges, spelled out. -/
private def GuardP (i : HInst) : Prop :=
  0 < i.1 ∧ (∀ j ∈ List.range i.2.length, ∀ k ∈ List.range i.2.length,
      ¬ (j < k ∧ i.2.getD j (0, 0) = i.2.getD k (0, 0))) ∧
    (∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ ¬ e.1 = e.2 ∧ ¬ ∃ e' ∈ i.2, e' = (e.2, e.1)) ∧
      i.1 ≤ i.2.length + 1

private instance instDecidablePredGuardP : DecidablePred GuardP := fun i => by
  unfold GuardP
  infer_instance

private theorem guardP_iff (i : HInst) :
    GuardP i ↔ HamiltonianPathUndirected.WellFormed i ∧ i.1 ≤ i.2.length + 1 := by
  unfold GuardP HamiltonianPathUndirected.WellFormed
  have hnd : i.2.Nodup ↔ ∀ j ∈ List.range i.2.length, ∀ k ∈ List.range i.2.length,
      ¬ (j < k ∧ i.2.getD j (0, 0) = i.2.getD k (0, 0)) := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    constructor
    · rintro h j hj k hk ⟨hjk, he⟩
      simp only [List.mem_range] at hj hk
      rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at he
      exact h j k hj hk hjk he
    · intro h j k hj hk hjk he
      refine h j (List.mem_range.mpr hj) k (List.mem_range.mpr hk) ⟨hjk, ?_⟩
      rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk, he]
  rw [hnd]
  simp only [exists_eq_right]
  tauto

private theorem pr_guard : PolyRaw (fun i : HInst => decide (GuardP i)) := by
  have hN : PolyRaw (fun i : HInst => i.1) := PolyRaw.fst
  have hM : PolyRaw (fun i : HInst => i.2.length) := PolyRaw.comp PolyRaw.snd PolyRaw.length
  -- distinct entries
  have hR : PolyRaw (fun q : HInst × ℕ => List.range q.1.2.length) :=
    (PolyRaw.comp PolyRaw.fst PolyRaw.snd).comp PolyRaw.rangeLength
  have hgD : ∀ {β : Type} [BitstringEncoding β] {E : β → List (ℕ × ℕ)} {k : β → ℕ},
      PolyRaw E → PolyRaw k → PolyRaw (fun b => (E b).getD (k b) (0, 0)) :=
    fun hE hk => (PolyRaw.pair hE hk).comp pr_getD
  have hin : PolyRaw (fun t : (HInst × ℕ) × ℕ =>
      decide (¬ (t.1.2 < t.2 ∧ t.1.1.2.getD t.1.2 (0, 0) = t.1.1.2.getD t.2 (0, 0)))) := by
    have hE : PolyRaw (fun t : (HInst × ℕ) × ℕ => t.1.1.2) :=
      PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd
    exact pr_not (pr_and (pr_lt (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.snd)
      ((PolyRaw.pair (hgD hE (PolyRaw.comp PolyRaw.fst PolyRaw.snd)) (hgD hE PolyRaw.snd)).comp
        pr_pairEq))
  have h2 := pr_all (h := fun i : HInst => List.range i.2.length)
    (P := fun i j => ∀ k ∈ List.range i.2.length,
      ¬ (j < k ∧ i.2.getD j (0, 0) = i.2.getD k (0, 0)))
    (PolyRaw.snd.comp PolyRaw.rangeLength) (pr_all hR hin)
  -- conditions on each edge
  have hrev : PolyRaw (fun p : HInst × (ℕ × ℕ) => decide (¬ ∃ e' ∈ p.1.2, e' = (p.2.2, p.2.1))) :=
    pr_not (pr_any (PolyRaw.comp PolyRaw.fst PolyRaw.snd) ((PolyRaw.pair PolyRaw.snd
      (PolyRaw.pair (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.snd)
        (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.fst))).comp pr_pairEq))
  have he1 : PolyRaw (fun p : HInst × (ℕ × ℕ) => p.2.1) := PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have he2 : PolyRaw (fun p : HInst × (ℕ × ℕ) => p.2.2) := PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have hn' : PolyRaw (fun p : HInst × (ℕ × ℕ) => p.1.1) := PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have h3 := pr_all (h := fun i : HInst => i.2)
    (P := fun i e => e.1 < i.1 ∧ e.2 < i.1 ∧ ¬ e.1 = e.2 ∧ ¬ ∃ e' ∈ i.2, e' = (e.2, e.1))
    PolyRaw.snd
    (pr_and (pr_lt he1 hn') (pr_and (pr_lt he2 hn') (pr_and (pr_not (pr_eq he1 he2)) hrev)))
  unfold GuardP
  exact pr_and (pr_lt (pr_c 0) hN) (pr_and h2 (pr_and h3 (pr_le hN (PolyRaw.natAdd hM (pr_c 1)))))

/-! ### Sticker orbits with two interior coordinates -/

-- The two coordinates are a row and a column, each taken up to reflection.
-- The last three bits indicate whether the first coordinate is the row, and
-- whether the first and second coordinates are reflected.
private abbrev Mark := Fin 3 × Bool × Bool × Bool × Bool
private abbrev Turn (n : ℕ) := Fin 3 × Fin n × Fin 3

private def normal (p : Mark) := (p.1, p.2.1)

private def quarter (b : Fin 3) : Mark → Mark
  | (a, s, o, u, v) =>
    if b = a then (a, s, !o, !v, u)
    else if b = a + 1 then (b + 1, !s, !o, v, u)
    else (b + 2, s, !o, v, !u)

private def matchLine (b : Fin 3) (row rev : Bool) : Mark → Bool
  | (a, _, o, u, v) => decide (b ≠ a) &&
    (if b = a + 1 then (o == row && u == rev) else (o != row && v == rev))

private def act (b t : Fin 3) (hit : Mark → Bool) (p : Mark) : Mark :=
  if hit p then (quarter b)^[t.val + 1] p else p

private def line (b t : Fin 3) (row rev : Bool) := act b t (matchLine b row rev)

private def stripe := line 1 1 true false

private def tip : Mark := (2, true, false, false, false)

private theorem four_quarters (b : Fin 3) (p : Mark) : (quarter b)^[4] p = p := by
  obtain ⟨a, s, o, u, v⟩ := p
  fin_cases b <;> fin_cases a <;> simp [Function.iterate_succ, quarter]

private theorem act_bij (b t : Fin 3) (hit : Mark → Bool)
    (h : ∀ p, hit (quarter b p) = hit p) : Function.Bijective (act b t hit) := by
  have hh (k : ℕ) (p : Mark) : hit ((quarter b)^[k] p) = hit p := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', h, ih]
  let f : ℕ → Mark → Mark := fun k p => if hit p then (quarter b)^[k] p else p
  have inv {j k : ℕ} (hj : j + k = 4) : Function.LeftInverse (f j) (f k) := by
    intro p
    by_cases hp : hit p
    · simp only [f, hp, ↓reduceIte, hh, ← Function.iterate_add_apply, hj, four_quarters]
    · simp [f, hp]
  have ht := t.isLt
  change Function.Bijective (f (t.val + 1))
  exact ⟨(inv (j := 3 - t.val) (by omega)).injective,
    (inv (k := 3 - t.val) (by omega)).surjective⟩

private theorem line_bij (b t : Fin 3) (o s : Bool) :
    Function.Bijective (line b t o s) := by
  apply act_bij
  rintro ⟨a, x, y, u, v⟩
  fin_cases b <;> fin_cases a <;> simp [matchLine, quarter] <;> cases y <;> cases o <;> simp

private def spin (k : Fin 4) : Mark → Mark
  | (a, s, o, u, v) =>
    if k = 0 then (a, s, o, u, v) else if k = 1 then (a, s, !o, !v, u)
    else if k = 2 then (a, s, o, !u, !v) else (a, s, !o, v, !u)

private def Framed (f : Mark → Mark) : Prop :=
  ∀ a s, ∃ k, ∀ o u v, f (a, s, o, u, v) = spin k (a, s, o, u, v)

private theorem spin_comp (k l : Fin 4) (p : Mark) :
    spin k (spin l p) = spin (k + l) p := by
  obtain ⟨a, s, o, u, v⟩ := p
  fin_cases k <;> fin_cases l <;> simp [spin]

private theorem Framed.comp {f g : Mark → Mark} (hf : Framed f) (hg : Framed g) :
    Framed (f ∘ g) := by
  intro a s
  obtain ⟨k, hk⟩ := hf a s
  obtain ⟨l, hl⟩ := hg a s
  refine ⟨k + l, fun o u v => ?_⟩
  rw [Function.comp_apply, hl, ← spin_comp]
  fin_cases l <;> exact hk _ _ _

private theorem Framed.normal {f : Mark → Mark} (hf : Framed f) (p : Mark) :
    normal (f p) = normal p := by
  obtain ⟨a, s, o, u, v⟩ := p
  obtain ⟨k, hk⟩ := hf a s
  rw [hk]
  fin_cases k <;> rfl

private def flipBoth (r : Bool) : Mark → Mark
  | (a, s, o, u, v) => (a, s, o, u ^^ r, v ^^ r)

-- Calibrate a single interior turn by looking at a row paired with a spare coordinate.
private theorem align {f : Mark → Mark} (hf : Framed f) (bij : Function.Bijective f)
    {b t : Fin 3} {r : Bool}
    (h : ∀ p, normal (stripe (f (line b t true r p))) = normal p) :
    ∀ p, f (line b t true r p) = stripe (f p) := by
  have hb : b = 1 := by
    by_contra hn
    let q : Mark := (b, true, decide (b = 0), false, false)
    obtain ⟨p, ep⟩ := bij.2 q
    have hp := (hf.normal p).symm.trans (congrArg normal ep)
    have ha : p.1 = b := congrArg Prod.fst hp
    have hl : line b t true r p = p := by
      obtain ⟨a, s, o, u, v⟩ := p
      change a = b at ha
      simp [line, act, matchLine, ha]
    have he := h p
    rw [hl, ep, hp] at he
    fin_cases b <;> first | exact hn rfl | exact absurd he (by decide)
  subst b
  have ax : ∀ p, (stripe p).1 = p.1 := by
    rintro ⟨a, s, o, u, v⟩
    fin_cases a <;> simp [stripe, line, act, Function.iterate_succ, quarter] <;>
      split <;> rfl
  have ht : t = 1 := by
    let p : Mark := (2, true, false, false, r)
    have e : (line 1 t true r p).1 = p.1 := by
      exact (congrArg Prod.fst (hf.normal _)).symm.trans
        ((ax _).symm.trans (congrArg (fun n : Fin 3 × Bool => n.1) (h p)))
    fin_cases t <;> cases r <;> first | rfl | exact absurd e (by decide)
  subst t
  have fx (a : Fin 3) (ha : a ≠ 1) (s o u v : Bool) :
      f (a, s, o, u, v) = flipBoth r (a, s, o, u, v) := by
    obtain ⟨k, hk⟩ := hf a s
    let p : Mark := (a, !s, decide (a = 0), r, r)
    have e := h p
    have hm : line 1 1 true r p = (a, s, decide (a = 0),
        if a = 0 then r else !r, if a = 0 then !r else r) := by
      fin_cases a <;> cases s <;> cases r <;> first | contradiction | rfl
    rw [hm, hk] at e
    rw [hk]
    fin_cases a <;> try contradiction
    all_goals fin_cases k <;> cases r <;>
      first | (simp [spin, flipBoth]; done) | (cases s <;> exact absurd e (by decide))
  have eq : ∀ p : Mark, p.1 ≠ 1 → f p = flipBoth r p := by
    rintro ⟨a, s, o, u, v⟩ ha
    exact fx a ha s o u v
  have comm : ∀ r p, flipBoth r (line 1 1 true r p) = stripe (flipBoth r p) := by
    rintro r ⟨a, s, o, u, v⟩
    fin_cases a <;> cases r <;> cases o <;> cases u <;> cases v <;> rfl
  rintro ⟨a, s, o, u, v⟩
  by_cases ha : a = 1
  · subst a
    obtain ⟨k, hk⟩ := hf 1 s
    change f (1, s, o, u, v) = stripe (f (1, s, o, u, v))
    rw [hk]
    fin_cases k <;> rfl
  · have hl : (line 1 1 true r (a, s, o, u, v)).1 ≠ 1 := by
      fin_cases a <;> cases r <;> cases o <;> cases u <;> cases v <;>
        first | contradiction | (intro h; exact ha h)
    rw [eq _ hl, eq _ ha, comm]

private def walk {α : Type} (f : α → Mark → Mark) (ms : List α) (p : Mark) :=
  ms.foldr f p

private theorem walk_append {α : Type} (f : α → Mark → Mark) (l r : List α) (p : Mark) :
    walk f (l ++ r) p = walk f l (walk f r p) := List.foldr_append

private theorem walk_bij {α : Type} {f : α → Mark → Mark} (h : ∀ a, Function.Bijective (f a))
    (ms : List α) : Function.Bijective (walk f ms) := by
  induction ms with
  | nil => exact Function.bijective_id
  | cons a l ih => exact (h a).comp ih

variable {n : ℕ}

private def Small (j : Fin n) : Prop := 0 < j.val ∧ 2 * j.val + 1 < n

private def tagged (j : Fin n) (m : Turn n) : Bool :=
  decide (m.2.1 = j ∨ m.2.1 = j.rev)

private def outside (m : Turn n) := act m.1 m.2.2 fun p =>
  decide (p.1 = m.1 ∧ m.2.1.val = if p.2.1 then n - 1 else 0)

private def interior (j : Fin n) (row : Bool) (m : Turn n) :=
  line m.1 m.2.2 row (decide (m.2.1 = j.rev))

private def watch (c : Fin n) (m : Turn n) :=
  if tagged c m then interior c false m else outside m

private def both (r c : Fin n) (m : Turn n) :=
  if tagged r m then interior r true m else watch c m

private theorem outside_bij (m : Turn n) : Function.Bijective (outside m) := by
  obtain ⟨b, j, t⟩ := m
  apply act_bij
  rintro ⟨a, s, o, u, v⟩
  fin_cases a <;> fin_cases b <;> simp [quarter]

private theorem watch_bij (c : Fin n) (m : Turn n) : Function.Bijective (watch c m) := by
  unfold watch
  split
  · exact line_bij ..
  · exact outside_bij m

private theorem outside_framed (m : Turn n) : Framed (outside m) := by
  obtain ⟨b, j, t⟩ := m
  intro a s
  by_cases h : a = b ∧ j.val = if s then n - 1 else 0
  · obtain ⟨rfl, hj⟩ := h
    refine ⟨⟨t.val + 1, by omega⟩, fun o u v => ?_⟩
    fin_cases t <;> simp [outside, act, hj, spin, Function.iterate_succ, quarter]
  · exact ⟨0, fun o u v => by simp [outside, act, h, spin]⟩

private theorem walk_framed (ms : List (Turn n)) : Framed (walk outside ms) := by
  induction ms with
  | nil => exact fun _ _ => ⟨0, fun _ _ _ => rfl⟩
  | cons a l ih => exact (outside_framed a).comp ih

private def orient (x : Fin n) (s : Bool) := if s then x.rev else x

private def pick (r c : Fin n) (o : Bool) := if o then r else c

private def locate (r c : Fin n) : Mark → Fin 3 × Bool × Fin n × Fin n
  | (a, s, o, u, v) => (a, s, orient (pick r c o) u, orient (pick r c (!o)) v)

private theorem orient_flip (x : Fin n) (s : Bool) : orient x (!s) = (orient x s).rev := by
  cases s <;> simp [orient]

private theorem locate_turn (r c : Fin n) (b : Fin 3) (p : Mark) :
    locate r c (quarter b p) = turnSticker b (locate r c p) := by
  obtain ⟨a, s, o, u, v⟩ := p
  fin_cases a <;> fin_cases b <;> simp [quarter, locate, turnSticker, stickerCubie, orient_flip]

private theorem locate_iter (r c : Fin n) (b : Fin 3) (p : Mark) (k : ℕ) :
    locate r c ((quarter b)^[k] p) = (turnSticker b)^[k] (locate r c p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', locate_turn, ih, Function.iterate_succ_apply']

private theorem tag_coord {r c : Fin n} (hr : Small r) (hc : Small c)
    (o u : Bool) (j : Fin n) :
    (orient (pick r c o) u = j) ↔
    ((j = r ∨ j = r.rev) ∧ o = true ∧ u = decide (j = r.rev)) ∨
    ((j = c ∨ j = c.rev) ∧ o = false ∧ u = decide (j = c.rev)) := by
  unfold Small at hr hc
  cases o <;> cases u <;> simp [orient, pick, Fin.ext_iff, Fin.val_rev] at * <;> omega

private def test (r c : Fin n) (m : Turn n) (p : Mark) : Bool :=
  if tagged r m then matchLine m.1 true (decide (m.2.1 = r.rev)) p
  else if tagged c m then matchLine m.1 false (decide (m.2.1 = c.rev)) p
  else decide (p.1 = m.1 ∧ m.2.1.val = if p.2.1 then n - 1 else 0)

private theorem test_iff {r c : Fin n} (hr : Small r) (hc : Small c) (hne : r ≠ c)
    (m : Turn n) (p : Mark) : test r c m p = true ↔
      stickerCubie (locate r c p).1 (locate r c p).2.1 (locate r c p).2.2.1
        (locate r c p).2.2.2 m.1 = m.2.1 := by
  obtain ⟨a, s, o, u, v⟩ := p
  obtain ⟨b, j, t⟩ := m
  by_cases ha : b = a
  · subst b
    unfold Small at hr hc
    simp [test, matchLine, tagged, locate, stickerCubie, Fin.ext_iff, Fin.val_rev]
    cases s <;> simp <;> omega
  · have hsep : (j = r ∨ j = r.rev) → ¬(j = c ∨ j = c.rev) := by
      unfold Small at hr hc
      simp [Fin.ext_iff, Fin.val_rev] at *
      omega
    by_cases hb : b = a + 1 <;>
      simp [test, tagged, matchLine, locate, stickerCubie, ha, Ne.symm ha, hb,
        tag_coord hr hc] <;> split_ifs <;> simp_all

private theorem locate_both {r c : Fin n} (hr : Small r) (hc : Small c) (hne : r ≠ c)
    (m : Turn n) (p : Mark) : locate r c (both r c m p) =
    if stickerCubie (locate r c p).1 (locate r c p).2.1 (locate r c p).2.2.1
        (locate r c p).2.2.2 m.1 = m.2.1 then
      (turnSticker m.1)^[m.2.2.val + 1] (locate r c p) else locate r c p := by
  simp only [← test_iff hr hc hne, ← locate_iter]
  by_cases h : tagged r m <;> by_cases h' : tagged c m <;>
    simp only [both, watch, interior, outside, line, act, test, h, h', Bool.false_eq_true,
      ↓reduceIte] <;> split_ifs <;> rfl

private theorem walk_agree {α : Type} {f g : α → Mark → Mark} {l : List α}
    (h : ∀ m ∈ l, f m = g m) : walk f l = walk g l := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    funext p
    change f m (walk f l p) = g m (walk g l p)
    rw [h m (by simp), ih fun a ha => h a (List.mem_cons_of_mem m ha)]

-- Read the column state at a cut in the move word. The two projections track the
-- column and the outer faces, or just the outer faces, respectively.
private def Seen (c : Fin n) (l : List (Turn n)) : Prop :=
  ∀ x y, normal (walk (watch c) l x) = normal tip →
    walk outside l x = stripe (walk outside l y) → normal (walk (watch c) l y) = normal tip

private theorem not_seen {c : Fin n} {l : List (Turn n)}
    (h : ∀ p, normal (walk (watch c) l p) = normal p) : ¬ Seen c l := by
  intro hs
  obtain ⟨x, hx⟩ := (walk_bij outside_bij l).2 tip
  obtain ⟨y, hy⟩ := (walk_bij outside_bij l).2 (stripe tip)
  have hnx : normal (walk (watch c) l x) = normal tip := by
    rw [h, ← (walk_framed l).normal x, hx]
  have he := hs x y hnx (by rw [hx, hy]; rfl)
  rw [h, ← (walk_framed l).normal y, hy] at he
  exact absurd he (by decide)

private theorem seen_step {c : Fin n} {m : Turn n} (l : List (Turn n)) (h : ¬tagged c m) :
    Seen c (l ++ [m]) ↔ Seen c l := by
  have hstep : ∀ p, walk (watch c) [m] p = outside m p := by
    intro p
    change watch c m p = _
    rw [watch, ite_eq_right h]
  simp only [Seen, walk_append, hstep]
  constructor
  · intro H x y
    obtain ⟨x, rfl⟩ := (outside_bij m).2 x
    obtain ⟨y, rfl⟩ := (outside_bij m).2 y
    exact H x y
  · exact fun H x y => H (outside m x) (outside m y)

private theorem clear_tag {r c : Fin n} {l : List (Turn n)} (h : ∀ a ∈ l, ¬tagged r a) :
    walk (both r c) l = walk (watch c) l :=
  walk_agree fun a ha => ite_eq_right (h a ha)

private theorem clear_watch {c : Fin n} {l : List (Turn n)} (h : ∀ a ∈ l, ¬tagged c a) :
    walk (watch c) l = walk outside l :=
  walk_agree fun a ha => ite_eq_right (h a ha)

private theorem without {r c : Fin n} {l u : List (Turn n)} {m : Turn n}
    (hl : ∀ a ∈ l, ¬tagged r a) (hu : ∀ a ∈ u, ¬tagged r a) (hm : tagged r m) (p : Mark) :
    walk (both r c) (l ++ m :: u) p =
      walk (watch c) l (interior r true m (walk (watch c) u p)) := by
  rw [walk_append, clear_tag hl]
  change walk (watch c) l (both r c m (walk (both r c) u p)) = _
  rw [both, ite_eq_left hm, clear_tag hu]

-- At the only turn of a row, the state records exactly the incident columns.
private theorem read_row {r c d : Fin n} {l u : List (Turn n)} {m : Turn n} {P : Prop}
    (hl : ∀ a ∈ l, ¬tagged r a) (hu : ∀ a ∈ u, ¬tagged r a) (hm : tagged r m)
    (hd : ∀ a ∈ l ++ m :: u, ¬tagged d a) (hc : ¬tagged c m) (hr : Small r)
    (hg : ∀ p, normal (stripe (walk (both r d) (l ++ m :: u) p)) = normal p)
    (hb : ∀ p, normal (walk (watch c) (l ++ m :: u) p) = normal p)
    (he : ∀ p, normal (walk (both r c) (l ++ m :: u) p) = normal tip →
      (P → normal p = normal tip) ∧ (walk (both r c) (l ++ m :: u) p = tip →
        normal p = normal tip → P)) : Seen c l ↔ P := by
  have hml : walk (watch c) [m] = id := by
    funext z
    change watch c m z = z
    rw [watch, ite_eq_right hc]
    have hj := hm
    simp only [tagged, decide_eq_true_eq, Fin.ext_iff, Fin.val_rev] at hj
    unfold Small at hr
    have ho : m.2.1.val ≠ if z.2.1 then n - 1 else 0 := by split <;> omega
    simp [outside, act, ho]
  have hal : ∀ q, walk outside l (interior r true m q) = stripe (walk outside l q) := by
    apply align (walk_framed l) (walk_bij outside_bij l)
    intro q
    obtain ⟨z, rfl⟩ := (walk_bij outside_bij u).2 q
    have e := hg z
    rw [without hl hu hm, clear_watch (c := d) (l := l) (fun a ha => hd a (by simp [ha])),
      clear_watch (c := d) (l := u) (fun a ha => hd a (by simp [ha]))] at e
    exact e.trans ((walk_framed u).normal z).symm
  have hp (q : Mark) (hx : normal (walk (watch c) l (interior r true m q)) = normal tip) :
      (P → normal (walk (watch c) l q) = normal tip) ∧
      (walk (watch c) l (interior r true m q) = tip →
        normal (walk (watch c) l q) = normal tip → P) := by
    obtain ⟨z, rfl⟩ := (walk_bij (watch_bij c) u).2 q
    have e := hb z
    rw [walk_append] at e
    change normal (walk (watch c) l (walk (watch c) [m] (walk (watch c) u z))) = _ at e
    rw [hml, id_eq] at e
    rw [e]
    have h := he z
    rw [without hl hu hm] at h
    exact h hx
  constructor
  · intro h
    obtain ⟨q, hq⟩ := ((walk_bij (watch_bij c) l).comp
      (show Function.Bijective (interior r true m) from line_bij ..)).2 tip
    change walk (watch c) l (interior r true m q) = tip at hq
    exact (hp q (congrArg normal hq)).2 hq (h _ _ (congrArg normal hq) (hal q))
  · intro h x y hx hy
    have hxy := (walk_bij outside_bij l).1 (hy.trans (hal y).symm)
    subst x
    exact (hp _ hx).1 h

/-! ### The scramble on a marked orbit -/

private abbrev Edge (i : HInst) := Fin i.2.length

private def edgeIdx (i : HInst) (e : Edge i) := colOf i e.val

private theorem row_small (i : HInst) (r : Row i) : Small (rowOf i r) := by
  have := side_big i
  have := idx_lt i r
  unfold Small
  rw [rowOf_val]
  omega

private theorem col_small (i : HInst) (e : Edge i) : Small (edgeIdx i e) := by
  have := side_big i
  have := e.isLt
  unfold Small edgeIdx
  rw [colOf_val i e.isLt]
  omega

private theorem col_inj (i : HInst) : Function.Injective (edgeIdx i) := by
  intro e f h
  have he := congrArg Fin.val h
  unfold edgeIdx at he
  rw [colOf_val i e.isLt, colOf_val i f.isLt] at he
  exact Fin.ext (by omega)

private theorem row_col_ne (i : HInst) (r : Row i) (e : Edge i) : rowOf i r ≠ edgeIdx i e := by
  intro h
  have he := congrArg Fin.val h
  unfold edgeIdx at he
  rw [rowOf_val, colOf_val i e.isLt] at he
  have := idx_lt i r
  omega

private theorem small_ne_rev {r c : Fin n} (hr : Small r) (hc : Small c) : r ≠ c.rev := by
  unfold Small at *
  rw [Ne, Fin.ext_iff, Fin.val_rev]
  omega

private theorem tag_inj {r c : Fin n} (hr : Small r) (hc : Small c) {m : Turn n}
    (h : tagged r m) (h' : tagged c m) : r = c := by
  simp only [tagged, decide_eq_true_eq, Fin.ext_iff, Fin.val_rev] at h h'
  unfold Small at *
  exact Fin.ext (by omega)

private theorem line_or_idle {r c j : Fin n} (hr : Small r) (hc : Small c)
    (hj : Small j) (b : Fin 3) :
    both r c (b, j, 1) = if j = r then line b 1 true false
      else if j = c then line b 1 false false else id := by
  have ho : outside (b, j, 1) = id := by
    funext p
    unfold Small at hj
    have he : j.val ≠ if p.2.1 then n - 1 else 0 := by split <;> omega
    simp [outside, act, he]
  simp [both, watch, tagged, interior, small_ne_rev hj hr, small_ne_rev hj hc, ho]

private def bar := line 0 1 false false

private theorem bar_bar (p : Mark) : bar (bar p) = p := by
  obtain ⟨a, s, o, u, v⟩ := p
  fin_cases a <;> cases o <;> cases u <;> cases v <;> first | rfl | cases s <;> rfl

private theorem walk_cols {r c : Fin n} (hr : Small r) (hc : Small c)
    {js : List (Fin n)} (hd : js.Nodup) (hj : ∀ j ∈ js, Small j ∧ j ≠ r) (p : Mark) :
    walk (both r c) (colMoves js) p = if c ∈ js then bar p else p := by
  induction js with
  | nil => simp [walk, colMoves]
  | cons j js ih =>
    obtain ⟨hs, hne⟩ := hj j (by simp)
    rw [List.nodup_cons] at hd
    change both r c (0, j, 1) (walk (both r c) (colMoves js) p) = _
    rw [line_or_idle hr hc hs, ite_eq_right hne, ih hd.2 (fun a ha => hj a (by simp [ha]))]
    by_cases h : j = c
    · subst j
      simp [hd.1, bar]
    · simp [h, Ne.symm h]

private theorem mem_cols {i : HInst} {v : Fin i.1} {j : Fin (side i)} :
    j ∈ cols i v ↔ ∃ e : Edge i, e.val ∈ incident i v ∧ edgeIdx i e = j := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    exact ⟨⟨k,(mem_incident.mp hk).1⟩, hk, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact List.mem_map_of_mem he

private theorem walk_block (i : HInst) {r c : Fin (side i)} (hr : Small r) (hc : Small c)
    (h1 : ∀ e, r ≠ edgeIdx i e) (h2 : ∀ v, rowOf i v ≠ c) (v : Row i) (p : Mark) :
    walk (both r c) (block (rc i v) (rowOf i v)) p =
      if rowOf i v = r then
        if c ∈ rc i v then bar (stripe (bar p)) else stripe p
      else p := by
  have hd : (rc i v).Nodup := cols_nodup i v.1
  have hj : ∀ j ∈ rc i v, Small j ∧ j ≠ r := by
    intro j h
    obtain ⟨e, _, rfl⟩ := mem_cols.mp h
    exact ⟨col_small i e, Ne.symm (h1 e)⟩
  have hm (q) : walk (both r c) [(1, rowOf i v, 1)] q =
      (if rowOf i v = r then stripe else id) q := by
    change both r c (1, rowOf i v, 1) q = _
    rw [line_or_idle hr hc (row_small i v), ite_eq_right (h2 v)]
    rfl
  rw [block, walk_append, walk_append, walk_cols hr hc hd hj, hm, walk_cols hr hc hd hj]
  split_ifs <;> first | rfl | exact bar_bar p

private theorem walk_scramble (i : HInst) {r c : Fin (side i)} (hr : Small r) (hc : Small c)
    (h1 : ∀ e, r ≠ edgeIdx i e) (h2 : ∀ v, rowOf i v ≠ c)
    (g : Mark → Mark) (h3 : ∀ v : Row i, rowOf i v = r → ∀ p,
      (if c ∈ rc i v then bar (stripe (bar p)) else stripe p) = g p)
    (h4 : (∀ v, rowOf i v ≠ r) → ∀ p, g p = p) (p : Mark) :
    walk (both r c) (scramble i) p = g p := by
  suffices hs : ∀ (l : List (Row i)), l.Nodup →
      walk (both r c) (l.flatMap fun v => block (rc i v) (rowOf i v)) p =
        if ∃ v ∈ l, rowOf i v = r then g p else p by
    rw [scramble, hs _ (rows_nodup i)]
    split
    · rfl
    · rename_i h
      exact (h4 (fun v he => h ⟨v, rows_mem i v, he⟩) p).symm
  intro l hl
  induction l with
  | nil => simp [walk]
  | cons v vs ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, walk_append, ih hl.2, walk_block i hr hc h1 h2]
    by_cases h : rowOf i v = r
    · have hx : ¬∃ w ∈ vs, rowOf i w = r := by
        rintro ⟨w, hw, he⟩
        exact (rows_sep i (show v ≠ w from fun e => hl.1 (e.symm ▸ hw))).1 (h.trans he.symm)
      rw [ite_eq_left h, ite_eq_right hx, h3 v h, ite_eq_left ⟨v, List.mem_cons_self .., h⟩]
    · rw [ite_eq_right h]
      simp [h]

private theorem locate_walk {r c : Fin n} (hr : Small r) (hc : Small c) (hne : r ≠ c)
    (l : List (Turn n)) (p : Mark) :
    posOfs l (locate r c p) = locate r c (walk (both r c) l p) := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    rw [posOfs, ih]
    exact (locate_both hr hc hne m _).symm

private def Spare (i : HInst) (ms : List (Turn (side i))) (d : Fin (side i)) : Prop :=
  Small d ∧ scale i < d.val ∧ ∀ m ∈ ms, ¬tagged d m

private theorem spare_exists (i : HInst) (ms : List (Turn (side i))) (hlen : ms.length ≤ budget i)
    (a : ℕ) : ∃ d, Spare i ms d ∧ d.val ≠ a := by
  let off := scale i + 1
  let l := (a - off) :: ((ms.map fun m => m.2.1.val - off) ++
    (ms.map fun m => m.2.1.rev.val - off))
  have h : l.toFinset.card < (Finset.range (2 * budget i + 2)).card := by
    have h1 := List.toFinset_card_le l
    rw [Finset.card_range]
    simp only [l, List.length_cons, List.length_append, List.length_map] at h1 ⊢
    omega
  obtain ⟨k, hk, hk'⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  rw [Finset.mem_range] at hk
  rw [List.mem_toFinset] at hk'
  have he : 2 * (off + k) + 1 < side i := by unfold off side; omega
  let d : Fin (side i) := ⟨off + k, by omega⟩
  have hd : d.val - off = k := by simp [d]
  refine ⟨d, ⟨⟨by simp [d, off], he⟩, by simp [d, off]; omega, ?_⟩, ?_⟩
  · intro m hm ht
    apply hk'
    simp only [tagged, decide_eq_true_eq] at ht
    apply List.mem_cons_of_mem
    rcases ht with h | h
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨m, hm, by rw [h, hd]⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨m, hm, by rw [h, Fin.rev_rev, hd]⟩)
  · intro ha
    exact hk' (List.mem_cons.mpr (.inl (by rw [← ha, hd])))

private theorem Spare.row {i : HInst} {ms : List (Turn (side i))} {d : Fin (side i)}
    (hd : Spare i ms d) (v : Row i) : rowOf i v ≠ d := by
  have hh := hd.2.1
  unfold scale at hh
  have := idx_lt i v
  rw [Ne, Fin.ext_iff, rowOf_val]
  omega

private theorem Spare.col {i : HInst} {ms : List (Turn (side i))} {d : Fin (side i)}
    (hd : Spare i ms d) (e : Edge i) : d ≠ edgeIdx i e := by
  have hh := hd.2.1
  unfold scale at hh
  have := e.isLt
  unfold edgeIdx
  rw [Ne, Fin.ext_iff, colOf_val i e.isLt]
  omega

private theorem blank {i : HInst} {ms : List (Turn (side i))} {d c : Fin (side i)}
    (hd : Spare i ms d) (hc : Small c) (h2 : ∀ v, rowOf i v ≠ c) (p : Mark) :
    walk (both d c) (scramble i ++ ms) p = walk (watch c) ms p := by
  rw [walk_append, clear_tag hd.2.2]
  exact walk_scramble i hd.1 hc hd.col h2 id
    (fun v hv => (hd.row v hv).elim) (fun _ _ => rfl) _

private def Preserves (i : HInst) (ms : List (Turn (side i))) :=
  ∀ r c, Small r → Small c → r ≠ c → ∀ p,
    normal (walk (both r c) (scramble i ++ ms) p) = normal p

private theorem preserves {i : HInst} {ms : List (Turn (side i))} (hlen : ms.length ≤ budget i)
    (hs : Solved (applyMoves ms (config (cubeOf i)))) : Preserves i ms := by
  obtain ⟨col, _, hcol⟩ := hs
  have eq : config (cubeOf i) = applyMoves (scramble i) (solvedConfig (side i)) := by
    funext a s u v
    exact facesOf_getD _ a s u v
  rw [eq] at hcol
  let paint : Fin 3 × Bool → ℕ := fun x => 2 * x.1.val + if x.2 then 0 else 1
  have hpaint (r c : Fin (side i)) (hr : Small r) (hc : Small c) (hne : r ≠ c) (p : Mark) :
      paint (normal (walk (both r c) (scramble i ++ ms) p)) = col p.1 p.2.1 := by
    let x := locate r c p
    have h := hcol x.1 x.2.1 x.2.2.1 x.2.2.2
    have he : applyMoves (scramble i ++ ms) (solvedConfig (side i)) x.1 x.2.1 x.2.2.1 x.2.2.2 =
        col x.1 x.2.1 := by simpa only [applyMoves, List.foldl_append] using h
    rw [applyMoves_eq] at he
    change colourAt _ (posOfs (scramble i ++ ms) (locate r c p)) = _ at he
    rw [locate_walk hr hc hne] at he
    exact he
  obtain ⟨d, hd, _⟩ := spare_exists i ms hlen 0
  obtain ⟨e, he, hne⟩ := spare_exists i ms hlen d.val
  have hdef (p : Mark) : paint (normal p) = col p.1 p.2.1 := by
    have hh := hpaint d e hd.1 he.1 (fun heq => hne (congrArg Fin.val heq.symm)) p
    rw [blank hd he.1 he.row, clear_watch he.2.2, (walk_framed ms).normal] at hh
    exact hh
  have hi : Function.Injective paint := by
    rintro ⟨a, s⟩ ⟨b, t⟩ hh
    cases s <;> cases t <;> simp [paint, Fin.ext_iff] at * <;> omega
  intro r c hr hc hne p
  exact hi ((hpaint r c hr hc hne p).trans (hdef p).symm)

private theorem Preserves.watch {i : HInst} {ms : List (Turn (side i))} {d : Fin (side i)}
    (hp : Preserves i ms) (hd : Spare i ms d) (e : Edge i) (p : Mark) :
    normal (walk (watch (edgeIdx i e)) ms p) = normal p := by
  have h := hp d _ hd.1 (col_small i e) (hd.col e) p
  rw [blank hd (col_small i e) (fun v => row_col_ne i v e)] at h
  exact h

private theorem Preserves.single {i : HInst} {ms : List (Turn (side i))} {d : Fin (side i)}
    (hp : Preserves i ms) (hd : Spare i ms d) (v : Row i) (p : Mark) :
    normal (stripe (walk (both (rowOf i v) d) ms p)) = normal p := by
  have h := hp _ _ (row_small i v) hd.1 (hd.row v) p
  rw [walk_append, walk_scramble i (row_small i v) hd.1 (row_col_ne i v) hd.row stripe] at h
  · exact h
  · intro w _ q
    have hn : d ∉ rc i w := by
      intro he
      obtain ⟨e, _, hh⟩ := mem_cols.mp he
      exact hd.col e hh.symm
    rw [ite_eq_right hn]
  · intro h
    exact (h v rfl).elim

private theorem Preserves.present {i : HInst} {ms : List (Turn (side i))} {d : Fin (side i)}
    (hp : Preserves i ms) (hd : Spare i ms d) (v : Row i) : 0 < ms.countP (tagged (rowOf i v)) := by
  by_contra! h
  have hc := List.countP_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  obtain ⟨q, hq⟩ := (walk_bij outside_bij ms).2 tip
  have he := hp.single hd v q
  rw [clear_tag hc, clear_watch hd.2.2, hq, ← (walk_framed ms).normal q, hq] at he
  exact absurd he (by decide)

private theorem bar_stripe {p : Mark} (h : normal p = normal tip) :
    normal (bar (stripe (bar p))) = normal tip := by
  obtain ⟨a, s, o, u, v⟩ := p
  simp only [normal, tip, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  cases o <;> cases u <;> cases v <;> rfl

private theorem Preserves.seen {i : HInst} {l u : List (Turn (side i))} {m : Turn (side i)}
    {d : Fin (side i)} (hp : Preserves i (l ++ m :: u)) (hd : Spare i (l ++ m :: u) d)
    (v : Row i) (hm : tagged (rowOf i v) m) (h1 : (l ++ m :: u).countP (tagged (rowOf i v)) = 1)
    (e : Edge i) : Seen (edgeIdx i e) l ↔ edgeIdx i e ∈ cols i v.1 := by
  rw [List.countP_append, List.countP_cons, ite_eq_left hm] at h1
  have hl : l.countP (tagged (rowOf i v)) = 0 := by omega
  have hu : u.countP (tagged (rowOf i v)) = 0 := by omega
  refine read_row (List.countP_eq_zero.mp hl) (List.countP_eq_zero.mp hu) hm hd.2.2
    (fun hc => row_col_ne i v e (tag_inj (row_small i v) (col_small i e) hm hc))
    (row_small i v) (hp.single hd v) (hp.watch hd e) ?_
  intro p hx
  let q := walk (both (rowOf i v) (edgeIdx i e)) (l ++ m :: u) p
  let g : Mark → Mark := fun x => if edgeIdx i e ∈ rc i v then bar (stripe (bar x)) else stripe x
  have he : normal (g q) = normal p := by
    have h := hp _ _ (row_small i v) (col_small i e) (row_col_ne i v e) p
    rw [walk_append, walk_scramble i (row_small i v) (col_small i e) (row_col_ne i v)
      (fun w => row_col_ne i w e) g] at h
    · exact h
    · intro w hw x
      have hwv : w = v := by by_contra hn; exact (rows_sep i hn).1 hw
      subst w
      rfl
    · intro h
      exact (h v rfl).elim
  rw [← he]
  change (edgeIdx i e ∈ rc i v → _) ∧ (q = tip → _ → edgeIdx i e ∈ rc i v)
  constructor
  · intro h
    simp only [g, ite_eq_left h]
    exact bar_stripe hx
  · intro hq h
    by_contra hn
    simp only [g, ite_eq_right hn, hq] at h
    exact absurd h (by decide)

/-! ### Counting moves -/

open scoped symmDiff

private def sig (i : HInst) (v : Fin i.1) := (cols i v).toFinset

private noncomputable def state (i : HInst) (l : List (Turn (side i))) : Finset (Fin (side i)) :=
  by
    classical
    exact (Finset.univ.image (edgeIdx i)).filter fun c => Seen c l

private theorem state_mem {i : HInst} {l : List (Turn (side i))} {c : Fin (side i)} :
    c ∈ state i l ↔ (∃ e, edgeIdx i e = c) ∧ Seen c l := by
  classical
  simp [state]

private theorem state_nil (i : HInst) : state i [] = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro c hc
  exact not_seen (c := c) (l := []) (fun _ => rfl) (state_mem.mp hc).2

private theorem state_end {i : HInst} {ms : List (Turn (side i))} {d : Fin (side i)}
    (hp : Preserves i ms) (hd : Spare i ms d) : state i ms = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro c hc
  obtain ⟨⟨e, rfl⟩, hs⟩ := state_mem.mp hc
  exact not_seen (hp.watch hd e) hs

private theorem state_row {i : HInst} {l u : List (Turn (side i))} {m : Turn (side i)}
    {d : Fin (side i)} (hp : Preserves i (l ++ m :: u)) (hd : Spare i (l ++ m :: u) d)
    (v : Row i) (hm : tagged (rowOf i v) m) (h1 : (l ++ m :: u).countP (tagged (rowOf i v)) = 1) :
    state i l = sig i v.1 := by
  ext c
  rw [state_mem, sig, List.mem_toFinset]
  constructor
  · rintro ⟨⟨e, rfl⟩, hs⟩
    exact (hp.seen hd v hm h1 e).mp hs
  · intro hc
    obtain ⟨e, _, rfl⟩ := mem_cols.mp hc
    exact ⟨⟨e, rfl⟩,(hp.seen hd v hm h1 e).mpr hc⟩

private def charge (i : HInst) (ms : List (Turn (side i))) :=
  ∑ v : Row i, ms.countP (tagged (rowOf i v))

-- One move either pays for a row or changes at most one column state.
private theorem one_step (i : HInst) (l u : List (Turn (side i))) (m : Turn (side i)) :
    (state i l ∆ state i (l ++ [m])).card + charge i (m :: u) ≤ 1 + charge i u := by
  classical
  let a := state i l ∆ state i (l ++ [m])
  let b := Finset.univ.filter fun v : Row i => tagged (rowOf i v) m
  have e : charge i (m :: u) = charge i u + b.card := by
    simp only [charge, List.countP_cons, Finset.sum_add_distrib, Finset.sum_boole, b, Nat.cast_id]
  have htag : ∀ x ∈ a, Small x ∧ tagged x m ∧ ∃ e, edgeIdx i e = x := by
    intro x hx
    rw [Finset.mem_symmDiff, state_mem, state_mem] at hx
    have hex : ∃ e, edgeIdx i e = x := hx.elim (fun h => h.1.1) (fun h => h.1.1)
    obtain ⟨j, rfl⟩ := hex
    refine ⟨col_small i j, ?_, j, rfl⟩
    by_contra hn
    rw [seen_step l hn] at hx
    tauto
  have ha : a.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy =>
    tag_inj (htag x hx).1 (htag y hy).1 (htag x hx).2.1 (htag y hy).2.1
  have hb : b.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro v hv w hw
    by_contra hn
    exact (rows_sep i hn).1 (tag_inj (row_small i v) (row_small i w)
      (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2)
  rw [e]
  change a.card + (_ + b.card) ≤ _
  by_cases h : 0 < a.card ∧ 0 < b.card
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp h.1
    obtain ⟨v, hv⟩ := Finset.card_pos.mp h.2
    obtain ⟨hs, ht, j, rfl⟩ := htag x hx
    exact (row_col_ne i v j (tag_inj (row_small i v) hs (Finset.mem_filter.mp hv).2 ht)).elim
  · omega

private theorem charge_le (i : HInst) (ms : List (Turn (side i))) : charge i ms ≤ ms.length := by
  induction ms with
  | nil => simp [charge]
  | cons m l ih =>
    have := one_step i [] l m
    rw [List.length_cons]
    omega

private theorem choose_rows {i : HInst} {ms : List (Turn (side i))} (hlen : ms.length ≤ budget i)
    (ha : ∀ v : Row i, 0 < ms.countP (tagged (rowOf i v))) :
    height i ≤ charge i ms ∧ ∀ v : Fin i.1, ∃ j : Fin (copies i),
      ms.countP (tagged (rowOf i (v, j))) = 1 := by
  let w (r : Row i) := ms.countP (tagged (rowOf i r)) - 1
  have he : charge i ms = (∑ r : Row i, w r) + height i := by
    have hh : height i = ∑ _ : Row i, (1 : ℕ) := by simp [height, Row]
    rw [hh, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    exact (Nat.sub_add_cancel (ha r)).symm
  refine ⟨by omega, ?_⟩
  intro v
  by_contra! hn
  have hsub : copies i ≤ ∑ j : Fin (copies i), w (v, j) := by
    calc
      _ = ∑ _ : Fin (copies i), (1 : ℕ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        have := ha (v, j)
        have := hn j
        unfold w
        omega
  rw [Fintype.sum_prod_type] at he
  have h := Finset.single_le_sum (f := fun v : Fin i.1 => ∑ j : Fin (copies i), w (v, j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have hb : 2 * (2 * i.2.length + 1 - i.1) < copies i := by unfold copies; omega
  have := charge_le i ms
  unfold budget at hlen
  omega

private def tour (i : HInst) : Finset (Fin (side i)) → List (Fin i.1) → ℕ
  | a, [] => a.card
  | a, v :: vs => (a ∆ sig i v).card + tour i (sig i v) vs

private theorem tour_le (i : HInst) (a b : Finset (Fin (side i))) (vs : List (Fin i.1)) :
    tour i a vs ≤ (a ∆ b).card + tour i b vs := by
  have ht (c : Finset (Fin (side i))) : (a ∆ c).card ≤ (a ∆ b).card + (b ∆ c).card :=
    (Finset.card_le_card (symmDiff_triangle a b c)).trans (Finset.card_union_le _ _)
  cases vs with
  | nil =>
    have h0 (s : Finset (Fin (side i))) : s ∆ ∅ = s := by
      ext x; simp [Finset.mem_symmDiff]
    simpa only [tour, h0] using ht ∅
  | cons v vs => have := ht (sig i v); rw [tour, tour]; omega

private theorem tour_bound {i : HInst} {ms : List (Turn (side i))}
    (f : Turn (side i) → Option (Fin i.1))
    (hf : ∀ l m u, ms = l ++ m :: u → ∀ v, f m = some v → state i l = sig i v)
    (hend : state i ms = ∅) : tour i ∅ (ms.filterMap f) + charge i ms ≤ ms.length := by
  suffices h : ∀ l u, ms = l ++ u →
      tour i (state i l) (u.filterMap f) + charge i u ≤ u.length by
    simpa [state_nil] using h [] ms (by simp)
  intro l u he
  induction u generalizing l with
  | nil => rw [List.append_nil] at he; subst l; simp [tour, hend, charge]
  | cons m u ih =>
    have h1 := ih (l ++ [m]) (by simpa using he)
    have h2 := one_step i l u m
    have h3 := tour_le i (state i l) (state i (l ++ [m])) (u.filterMap f)
    cases h : f m with
    | none => simp only [List.filterMap_cons, h, List.length_cons]; omega
    | some v =>
      have heq := hf l m u he v h
      rw [List.filterMap_cons, h, List.length_cons]
      change tour _ _ (v :: _) + _ ≤ _
      rw [tour, ← heq]
      simp only [symmDiff_self, Finset.bot_eq_empty, Finset.card_empty]
      omega

-- Sample the column states at one singly turned row of each vertex.
private theorem samples {i : HInst} {ms : List (Turn (side i))} (hlen : ms.length ≤ budget i)
    (hp : Preserves i ms) :
    ∃ p, (List.finRange i.1).Perm p ∧ tour i ∅ p + height i ≤ budget i := by
  classical
  obtain ⟨d, hd, _⟩ := spare_exists i ms hlen 0
  obtain ⟨hb, hc⟩ := choose_rows hlen (hp.present hd)
  choose j hj using hc
  let t (v : Fin i.1) := tagged (rowOf i (v, j v))
  let f (m : Turn (side i)) := if h : ∃ v, t v m then some h.choose else none
  have iff' (m : Turn (side i)) (v : Fin i.1) : f m = some v ↔ t v m := by
    unfold f
    split_ifs with h
    · rw [Option.some.injEq]
      constructor
      · intro e; rw [← e]; exact h.choose_spec
      · intro hv
        by_contra hn
        exact (rows_sep i (show (h.choose, j h.choose) ≠ (v, j v) from
          fun e => hn (Prod.mk.inj e).1)).1
          (tag_inj (row_small i _) (row_small i _) h.choose_spec hv)
    · exact iff_of_false (by simp) (fun hv => h ⟨v, hv⟩)
  refine ⟨ms.filterMap f, ?_, ?_⟩
  · have cnt (v) (l : List (Turn (side i))) : (l.filterMap f).count v = l.countP (t v) := by
      induction l with
      | nil => rfl
      | cons m l ih =>
        rw [List.filterMap_cons, List.countP_cons]
        simp only [← iff' m v]
        cases h : f m with
        | none => simp [ih]
        | some w => simp [List.count_cons, ih]
    have hd' := List.nodup_iff_count_le_one.mpr
      (show ∀ v, (ms.filterMap f).count v ≤ 1 by intro v; rw [cnt]; exact (hj v).le)
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) hd').mpr
    intro v
    have hv : 0 < ms.countP (t v) := by simp [t, hj]
    obtain ⟨m, hm, ht⟩ := List.countP_pos_iff.mp hv
    exact iff_of_true (List.mem_finRange _) (List.mem_filterMap.mpr ⟨m, hm,(iff' m v).mpr ht⟩)
  · have h := tour_bound f (ms := ms) (fun l m u he v hm => by
        subst ms
        exact state_row hp hd (v, j v) ((iff' m v).mp hm) (hj v)) (state_end hp hd)
    omega

/-! ### Paths and the sharp lower bound -/

private theorem common_edge {i : HInst} {v w : Fin i.1} (hne : v ≠ w)
    {x : Fin (side i)} (hx : x ∈ sig i v ∩ sig i w) :
    ∃ e : Edge i, edgeIdx i e = x ∧
      (i.2[e.val] = (v.val, w.val) ∨ i.2[e.val] = (w.val, v.val)) := by
  simp only [Finset.mem_inter, sig, List.mem_toFinset, mem_cols] at hx
  obtain ⟨⟨e, he, rfl⟩, ⟨f, hf, h⟩⟩ := hx
  have h' := col_inj i h
  subst f
  refine ⟨e, rfl,?_⟩
  rw [mem_incident, List.getD_eq_getElem _ _ e.isLt] at he hf
  have hn : v.val ≠ w.val := fun h => hne (Fin.ext h)
  rcases he.2 with h | h <;> rcases hf.2 with k | k <;>
    simp only [Prod.ext_iff] <;> omega

private theorem common_le {i : HInst} (h : HamiltonianPathUndirected.WellFormed i)
    {v w : Fin i.1} (hne : v ≠ w) : (sig i v ∩ sig i w).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨e, rfl, he⟩ := common_edge hne hx
  obtain ⟨f, rfl, hf⟩ := common_edge hne hy
  by_cases hh : i.2[e.val] = i.2[f.val]
  · exact congrArg (edgeIdx i) (Fin.ext (h.2.1.getElem_inj_iff.mp hh))
  · have hrev := (h.2.2 _ (List.getElem_mem (l := i.2) e.isLt)).2.2.2
    apply (hrev _).elim
    have hm := List.getElem_mem (l := i.2) f.isLt
    rcases he with he | he <;> rcases hf with hf | hf <;>
      first | exact (hh (he.trans hf.symm)).elim | (rw [he]; rw [hf] at hm; exact hm)

private theorem common_adj {i : HInst} {v w : Fin i.1} (hne : v ≠ w)
    (hc : 0 < (sig i v ∩ sig i w).card) : (Graph i).Adj v w := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hc
  obtain ⟨e, _, he⟩ := common_edge hne hx
  have hm := List.getElem_mem (l := i.2) e.isLt
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨hne, ?_⟩
  rcases he with h | h <;> rw [h] at hm
  · exact Or.inl hm
  · exact Or.inr hm

private theorem diff_card (a b : Finset (Fin n)) :
    (a ∆ b).card + 2 * (a ∩ b).card = a.card + b.card := by
  have hd : Disjoint (a \ b) (b \ a) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_sdiff]
    tauto
  change ((a \ b) ∪ (b \ a)).card + _ = _
  rw [Finset.card_union_of_disjoint hd]
  have ha := Finset.card_sdiff_add_card_inter a b
  have hb := Finset.card_sdiff_add_card_inter b a
  rw [Finset.inter_comm b a] at hb
  omega

private def Tight (i : HInst) (v : Fin i.1) (vs : List (Fin i.1)) :=
  ∀ j (h : j + 1 < (v :: vs).length), (Graph i).Adj ((v :: vs)[j]'(Nat.lt_of_succ_lt h))
    ((v :: vs)[j + 1]'h)

-- Distinct vertices can save at most one pair of column turns, and only if adjacent.
private theorem tour_sharp {i : HInst} (h : HamiltonianPathUndirected.WellFormed i)
    (vs : List (Fin i.1)) (v : Fin i.1) (hd : (v :: vs).Nodup) :
    (sig i v).card + 2 * (vs.map fun w => (sig i w).card).sum ≤
        tour i (sig i v) vs + 2 * vs.length ∧
      (tour i (sig i v) vs + 2 * vs.length ≤
        (sig i v).card + 2 * (vs.map fun w => (sig i w).card).sum → Tight i v vs) := by
  induction vs generalizing v with
  | nil => simp [tour, Tight]
  | cons w ws ih =>
    rw [List.nodup_cons] at hd
    have hn : v ≠ w := fun e => hd.1 (e.symm ▸ List.mem_cons_self ..)
    have h1 := common_le h hn
    have h2 := diff_card (sig i v) (sig i w)
    obtain ⟨hl, ht⟩ := ih w hd.2
    rw [tour, List.map_cons, List.sum_cons, List.length_cons]
    refine ⟨by omega, fun he => ?_⟩
    have hw := ht (by omega)
    intro j hj
    cases j with
    | zero =>
      have hpos : 0 < (sig i v ∩ sig i w).card := by omega
      exact common_adj (i := i) hn hpos
    | succ j => exact hw j (by simpa using hj)

private theorem cubeOf_sound {i : HInst} (h : HamiltonianPathUndirected.WellFormed i)
    (hm : i.1 ≤ i.2.length + 1) (hf : RubiksCubeFeasible (cubeOf i)) :
    HamiltonianPathUndirectedFeasible i := by
  obtain ⟨ms, hlen, hs⟩ := hf
  change List (Turn (side i)) at ms
  change ms.length ≤ budget i at hlen
  obtain ⟨p, hp, ht⟩ := samples hlen (preserves hlen hs)
  have hd := hp.nodup_iff.mp (List.nodup_finRange _)
  have hl : p.length = i.1 := hp.length_eq.symm.trans List.length_finRange
  have hs' : (p.map fun v => (sig i v).card).sum = 2 * i.2.length := by
    rw [← (hp.map (fun v => (sig i v).card)).sum_eq]
    simpa only [sig, List.toFinset_card_of_nodup (cols_nodup i _)] using sum_cols h
  refine ⟨p, hd, hl, fun v => hp.mem_iff.mp (List.mem_finRange _),?_⟩
  cases p with
  | nil => have := h.1; simp at hl; omega
  | cons v vs =>
    apply (tour_sharp h vs v hd).2
    simp only [List.map_cons, List.sum_cons] at hs'
    simp only [List.length_cons] at hl
    have h0 : (∅ : Finset (Fin (side i))) ∆ sig i v = sig i v := by
      ext x; simp [Finset.mem_symmDiff]
    rw [tour, h0] at ht
    unfold budget at ht
    omega

/-! ### The reduction on all instances -/

/-- A fixed no-instance: side length `0`. -/
private def noInst : RubiksCubeInstance := (0, [], 0)

private theorem not_wellFormed_noInst : ¬ WellFormed noInst := fun h => by
  have := h.1
  simp [noInst] at this

open Classical in
private noncomputable def reduceI (i : HInst) : RubiksCubeInstance :=
  if HamiltonianPathUndirected.WellFormed i ∧ i.1 ≤ i.2.length + 1 then cubeOf i else noInst

private noncomputable def reduceBits (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := HInst) x).elim noInst reduceI)

private theorem reduceBits_correct (x : List Bool) :
    hamiltonianPathUndirectedDec x = rubiksCubeDec (reduceBits x) := by
  unfold reduceBits hamiltonianPathUndirectedDec
  cases hx : bitDecode (α := HInst) x with
  | none =>
    simp only [Option.elim_none, rubiksCubeDec, bitDecode_bitEncode]
    simp [not_wellFormed_noInst]
  | some i =>
    simp only [Option.elim_some, rubiksCubeDec, bitDecode_bitEncode]
    by_cases hw : HamiltonianPathUndirected.WellFormed i ∧ i.1 ≤ i.2.length + 1
    · have hr : reduceI i = cubeOf i := by simp [reduceI, hw]
      rw [hr, decide_eq_decide]
      exact ⟨fun h => ⟨cubeOf_wellFormed, cubeOf_complete hw.1 h.2⟩,
        fun h => ⟨hw.1, cubeOf_sound hw.1 hw.2 h.2⟩⟩
    · have hr : reduceI i = noInst := by simp [reduceI, hw]
      rw [hr]
      simp only [not_wellFormed_noInst, false_and, decide_false, decide_eq_false_iff_not]
      exact fun h => hw ⟨h.1, le_of_feasible h.2⟩

private theorem reduceI_eq (i : HInst) : reduceI i = if GuardP i then ncube i else noInst := by
  unfold reduceI
  by_cases h : HamiltonianPathUndirected.WellFormed i ∧ i.1 ≤ i.2.length + 1
  · have hg : GuardP i := (guardP_iff i).mpr h
    simp only [h, hg, and_self, ↓reduceIte, cubeOf_eq_ncube h.2]
  · have hg : ¬ GuardP i := fun g => h ((guardP_iff i).mp g)
    simp only [h, hg, ↓reduceIte]

private theorem isPolyTime_reduceBits : IsPolyTime reduceBits := by
  have hc : PolyCanonical HInst := polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hd : FrameLoop.PolyDecodable HInst :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
  have hg : PolyRaw reduceI :=
    (pr_ite pr_guard pr_ncube (PolyRaw.const noInst)).congr fun i => (reduceI_eq i).symm
  exact (PolyRaw.decodeElim hc hd hg noInst).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem hamiltonianPathUndirectedDec_polyManyOneRed_rubiksCube :
    Cslib.Complexity.PolyManyOneRed hamiltonianPathUndirectedDec rubiksCubeDec :=
  ⟨reduceBits, isPolyTime_reduceBits, reduceBits_correct⟩

/-- **SAT reduces to RUBIK'S CUBE (n × n × n, Slice Turn Metric).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Demaine, Eisenstat and Rudoy (2018), Problem 2. -/
public theorem satDec_polyManyOneRed_rubiksCube :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec rubiksCubeDec :=
  Cslib.Complexity.PolyManyOneRed.trans satDec_polyManyOneRed_hamiltonianPathUndirected
    hamiltonianPathUndirectedDec_polyManyOneRed_rubiksCube

end MetaMathlibExt.Complexity.NPComplete.RubiksCube
