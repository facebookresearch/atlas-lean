/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RubiksCubeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.RubiksCubeDiameter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Tactic.FinCases

/-!
# RUBIK'S CUBE (n × n × n, Slice Turn Metric) belongs to NP

A certificate for an instance `(n, faces, k)` is a pair `(w, v)` of move lists, each in reverse
order: the moves of `w` make the configuration of the instance from the canonical solved cube, and
the at most `k` moves of `v` solve it. The check follows each sticker position back through the
moves to the solved cube, where the colour of a sticker is the number of its face.

* `check_iff`, `check_sound`, `exists_certificate`: a passing certificate gives a well-formed
  solvable instance, and such an instance has a passing certificate with two lists of at most
  `c (n + 1)²` moves, for the constant `c` of `exists_short_moves_solvedConfig`.
* `polyCheck`, `verify`, `polyVerify`: the check and the verifier on bit strings take polynomial
  time.
* `rubiksCube_mem_NP`: RUBIK'S CUBE (n × n × n, Slice Turn Metric) belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RubiksCube

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop (PolyDecodable polyDecodable_nat
  polyDecodable_prod polyDecodable_list decode_pair_fields decode_pair_isSome firstFrame_delimit
  afterFrame_delimit sum_le_of_decode)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyDelimit)

variable {n : ℕ}

/-! ### Following a sticker position back through a move list -/

/-- A sticker position `(a, s, u, v)` with coordinates in `ℕ`. -/
private abbrev Pos := ℕ × Bool × ℕ × ℕ

/-- A move `(b, j, t)` with coordinates in `ℕ`. -/
private abbrev Turn := ℕ × ℕ × ℕ

/-- The axis after `a`. -/
private def next (a : ℕ) : ℕ := if a = 0 then 1 else if a = 1 then 2 else 0

/-- `turnSticker b` on coordinates in `ℕ`. -/
private def quarter (n b : ℕ) (x : Pos) : Pos :=
  if x.1 = b then (x.1, x.2.1, n - 1 - x.2.2.2, x.2.2.1)
  else if x.1 = next b then (next x.1, x.2.1, x.2.2.2, n - 1 - x.2.2.1)
  else (next b, !x.2.1, x.2.2.2, x.2.2.1)

/-- The coordinate along `b` of the cubie of a sticker. -/
private def coord (n b : ℕ) (x : Pos) : ℕ :=
  if x.1 = b then (if x.2.1 then n - 1 else 0) else if x.1 = next b then x.2.2.2 else x.2.2.1

/-- The position whose colour the move `m` brings to `x`. -/
private def step (n : ℕ) (x : Pos) (m : Turn) : Pos :=
  if coord n m.1 x = m.2.1 then
    (if m.2.2 = 0 then quarter n m.1 x
      else if m.2.2 = 1 then quarter n m.1 (quarter n m.1 x)
      else quarter n m.1 (quarter n m.1 (quarter n m.1 x)))
  else x

/-- The colour of a position on the canonical solved cube. -/
private def color (x : Pos) : ℕ := 2 * x.1 + if x.2.1 then 0 else 1

/-- The colour that the reversed move list `w` brings to `x` from the canonical solved cube. -/
private def walk (n : ℕ) (w : List Turn) (x : Pos) : ℕ := color (w.foldl (step n) x)

/-- `step` on sticker positions with coordinates in `Fin n`. -/
private def pull (x : Fin 3 × Bool × Fin n × Fin n) (m : Fin 3 × Fin n × Fin 3) :
    Fin 3 × Bool × Fin n × Fin n :=
  if stickerCubie x.1 x.2.1 x.2.2.1 x.2.2.2 m.1 = m.2.1 then
    (turnSticker m.1)^[(m.2.2 : ℕ) + 1] x
  else x

/-- A sticker position with its coordinates read in `ℕ`. -/
private def posOf (x : Fin 3 × Bool × Fin n × Fin n) : Pos := (x.1, x.2.1, x.2.2.1, x.2.2.2)

/-- A move with its coordinates read in `ℕ`. -/
private def turnOf (m : Fin 3 × Fin n × Fin 3) : Turn := (m.1, m.2.1, m.2.2)

private theorem quarter_posOf (b : Fin 3) (x : Fin 3 × Bool × Fin n × Fin n) :
    quarter n b (posOf x) = posOf (turnSticker b x) := by
  obtain ⟨a, s, u, v⟩ := x
  have hu := u.isLt
  have hv := v.isLt
  fin_cases a <;> fin_cases b <;>
    simp [quarter, posOf, turnSticker, stickerCubie, next, Fin.val_rev] <;> omega

private theorem coord_posOf (b : Fin 3) (x : Fin 3 × Bool × Fin n × Fin n) :
    coord n b (posOf x) = stickerCubie x.1 x.2.1 x.2.2.1 x.2.2.2 b := by
  obtain ⟨a, s, u, v⟩ := x
  fin_cases a <;> fin_cases b <;> cases s <;> simp [coord, posOf, stickerCubie, next]

private theorem step_posOf (m : Fin 3 × Fin n × Fin 3) (x : Fin 3 × Bool × Fin n × Fin n) :
    step n (posOf x) (turnOf m) = posOf (pull x m) := by
  obtain ⟨b, j, t⟩ := m
  by_cases h : stickerCubie x.1 x.2.1 x.2.2.1 x.2.2.2 b = j
  · subst h
    fin_cases t <;> simp [step, pull, turnOf, coord_posOf, quarter_posOf]
  · have h' : (stickerCubie x.1 x.2.1 x.2.2.1 x.2.2.2 b : ℕ) ≠ j := fun he => h (Fin.ext he)
    simp only [step, pull, turnOf, coord_posOf, h, h', ↓reduceIte]

/-- The colour of a position after a sequence of moves is the colour of another one before it. -/
private theorem applyMoves_eq (l : List (Fin 3 × Fin n × Fin 3)) (C : Config n)
    (x : Fin 3 × Bool × Fin n × Fin n) :
    applyMoves l C x.1 x.2.1 x.2.2.1 x.2.2.2 =
      (fun y : Fin 3 × Bool × Fin n × Fin n => C y.1 y.2.1 y.2.2.1 y.2.2.2)
        (l.reverse.foldl pull x) := by
  induction l generalizing C with
  | nil => rfl
  | cons m l ih =>
    change applyMoves l (applyMove m C) _ _ _ _ = _
    rw [ih, List.reverse_cons, List.foldl_append]
    generalize l.reverse.foldl pull x = y
    simp only [List.foldl_cons, List.foldl_nil, applyMove, pull]
    split_ifs <;> rfl

private theorem walk_posOf (l : List (Fin 3 × Fin n × Fin 3))
    (x : Fin 3 × Bool × Fin n × Fin n) :
    walk n (l.map turnOf) (posOf x) =
      applyMoves l.reverse (solvedConfig n) x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have h : (l.map turnOf).foldl (step n) (posOf x) = posOf (l.foldl pull x) := by
    induction l generalizing x with
    | nil => rfl
    | cons m l ih => rw [List.map_cons, List.foldl_cons, step_posOf, ih, List.foldl_cons]
  rw [walk, h, applyMoves_eq, List.reverse_reverse]
  rfl

/-! ### The check -/

/-- A certificate: two move lists, each in reverse order. -/
private abbrev Certificate := List Turn × List Turn

/-- The faces `+x, -x, +y, -y, +z, -z`, in the order of an instance. -/
private def faces : List (ℕ × Bool) :=
  [(0, true), (0, false), (1, true), (1, false), (2, true), (2, false)]

/-- The coordinates of the move `m` are in range. -/
private def validB (n : ℕ) (m : Turn) : Bool :=
  decide (m.1 < 3) && (decide (m.2.1 < n) && decide (m.2.2 < 3))

/-- `F` consists of six `n × n` arrays of colours below `6`. -/
private def shapeB (n : ℕ) (F : List (List (List ℕ))) : Bool :=
  decide (F.length = 6) && F.all fun face =>
    decide (face.length = n) && face.all fun row =>
      decide (row.length = n) && row.all fun c => decide (c < 6)

/-- On every sticker, `w` brings the colour that `F` lists, and `v` brings the colour that it
brings to the first sticker of the face. -/
private def cellsB (n : ℕ) (F : List (List (List ℕ))) (w v : List Turn) : Bool :=
  (F.zip faces).all fun fd => fd.1.zipIdx.all fun ru => ru.1.zipIdx.all fun cv =>
    decide (cv.1 = walk n w (fd.2.1, fd.2.2, ru.2, cv.2)) &&
      decide (walk n v (fd.2.1, fd.2.2, ru.2, cv.2) = walk n v (fd.2.1, fd.2.2, 0, 0))

/-- `v` brings different colours to the first stickers of different faces. -/
private def distinctB (n : ℕ) (v : List Turn) : Bool :=
  faces.all fun d => faces.all fun e =>
    decide (color (d.1, d.2, 0, 0) = color (e.1, e.2, 0, 0)) ||
      !decide (walk n v (d.1, d.2, 0, 0) = walk n v (e.1, e.2, 0, 0))

/-- The check of a certificate `(w, v)` against an instance `(n, F, k)`. -/
private def check (p : RubiksCubeInstance × Certificate) : Bool :=
  decide (0 < p.1.1) && (shapeB p.1.1 p.1.2.1 && (p.2.1.all (validB p.1.1) &&
    (p.2.2.all (validB p.1.1) && (decide (p.2.2.length < p.1.2.2 + 1) &&
      (cellsB p.1.1 p.1.2.1 p.2.1 (p.2.2 ++ p.2.1) && distinctB p.1.1 (p.2.2 ++ p.2.1))))))

/-! ### Correctness of the check -/

private theorem exists_moves_of_valid {w : List Turn} (h : w.all (validB n) = true) :
    ∃ l : List (Fin 3 × Fin n × Fin 3), w = l.map turnOf := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons m w ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨l, rfl⟩ := ih h.2
    obtain ⟨b, j, t⟩ := m
    simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨(⟨b, h.1.1⟩, ⟨j, h.1.2.1⟩, ⟨t, h.1.2.2⟩) :: l, rfl⟩

private theorem valid_map_turnOf (l : List (Fin 3 × Fin n × Fin 3)) :
    (l.map turnOf).all (validB n) = true := by
  simp [validB, turnOf]

private theorem shapeB_iff {F : List (List (List ℕ))} : shapeB n F = true ↔ F.length = 6 ∧
    ∀ face ∈ F, face.length = n ∧ ∀ row ∈ face, row.length = n ∧ ∀ c ∈ row, c < 6 := by
  simp only [shapeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]

private theorem mem_faces {d : ℕ × Bool} : d ∈ faces ↔ ∃ (a : Fin 3) (s : Bool), d = (↑a, s) := by
  constructor
  · intro h
    simp only [faces, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, _, rfl⟩, ⟨0, _, rfl⟩, ⟨1, _, rfl⟩, ⟨1, _, rfl⟩, ⟨2, _, rfl⟩, ⟨2, _, rfl⟩]
  · rintro ⟨a, s, rfl⟩
    fin_cases a <;> cases s <;> simp [faces]

/-- A check of every entry of an `n × n` array. -/
private theorem all_cells {face : List (List ℕ)} (h₁ : face.length = n)
    (h₂ : ∀ row ∈ face, row.length = n) (P : ℕ → ℕ → ℕ → Bool) :
    (face.zipIdx.all fun ru => ru.1.zipIdx.all fun cv => P cv.1 ru.2 cv.2) = true ↔
      ∀ u v : Fin n, P ((face.getD u []).getD v 0) u v = true := by
  simp only [List.all_eq_true, Prod.forall, List.mem_zipIdx_iff_getElem?]
  constructor
  · intro h u v
    have hu : (u : ℕ) < face.length := h₁ ▸ u.isLt
    have hv : (v : ℕ) < face[(u : ℕ)].length := (h₂ _ (List.getElem_mem hu)).symm ▸ v.isLt
    rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv]
    exact h _ _ (List.getElem?_eq_getElem hu) _ _ (List.getElem?_eq_getElem hv)
  · intro h row u hu c v hv
    obtain ⟨hu', rfl⟩ := List.getElem?_eq_some_iff.1 hu
    obtain ⟨hv', rfl⟩ := List.getElem?_eq_some_iff.1 hv
    have := h ⟨u, h₁ ▸ hu'⟩ ⟨v, h₂ _ (List.getElem_mem hu') ▸ hv'⟩
    rwa [List.getD_eq_getElem _ _ hu', List.getD_eq_getElem _ _ hv'] at this

private theorem cellsB_iff {F : List (List (List ℕ))} (hF : shapeB n F = true) (k : ℕ)
    (w v : List Turn) : cellsB n F w v = true ↔
      ∀ (a : Fin 3) (s : Bool) (i j : Fin n),
        config (n, F, k) a s i j = walk n w (a, s, i, j) ∧
          walk n v (a, s, i, j) = walk n v (a, s, 0, 0) := by
  obtain ⟨h₆, hF⟩ := shapeB_iff.1 hF
  obtain ⟨f₀, f₁, f₂, f₃, f₄, f₅, rfl⟩ : ∃ f₀ f₁ f₂ f₃ f₄ f₅, F = [f₀, f₁, f₂, f₃, f₄, f₅] := by
    match F, h₆ with
    | [f₀, f₁, f₂, f₃, f₄, f₅], _ => exact ⟨_, _, _, _, _, _, rfl⟩
  have hc : ∀ f ∈ [f₀, f₁, f₂, f₃, f₄, f₅], ∀ d : ℕ × Bool, ((f.zipIdx.all fun ru =>
      ru.1.zipIdx.all fun cv => decide (cv.1 = walk n w (d.1, d.2, ru.2, cv.2)) &&
        decide (walk n v (d.1, d.2, ru.2, cv.2) = walk n v (d.1, d.2, 0, 0))) = true ↔
      ∀ i j : Fin n, (f.getD i []).getD j 0 = walk n w (d.1, d.2, i, j) ∧
        walk n v (d.1, d.2, i, j) = walk n v (d.1, d.2, 0, 0)) := fun f hf d => by
    rw [all_cells (hF f hf).1 (fun row hrow => ((hF f hf).2 row hrow).1) fun c i j =>
      decide (c = walk n w (d.1, d.2, i, j)) &&
        decide (walk n v (d.1, d.2, i, j) = walk n v (d.1, d.2, 0, 0))]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  simp only [cellsB, faces, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true]
  rw [hc f₀ (by simp) (0, true), hc f₁ (by simp) (0, false), hc f₂ (by simp) (1, true),
    hc f₃ (by simp) (1, false), hc f₄ (by simp) (2, true), hc f₅ (by simp) (2, false)]
  constructor
  · rintro ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ a s
    fin_cases a <;> cases s
    exacts [h₁, h₀, h₃, h₂, h₅, h₄]
  · intro h
    exact ⟨h 0 true, h 0 false, h 1 true, h 1 false, h 2 true, h 2 false⟩

private theorem color_injective {a b : Fin 3} {s t : Bool}
    (h : color ((a : ℕ), s, 0, 0) = color ((b : ℕ), t, 0, 0)) : (a, s) = (b, t) := by
  fin_cases a <;> fin_cases b <;> cases s <;> cases t <;> simp [color] at h ⊢

/-- **What the check asks** of two move lists whose coordinates are in range. -/
private theorem check_iff {F : List (List (List ℕ))} {k : ℕ}
    (l₁ l₂ : List (Fin 3 × Fin n × Fin 3)) :
    check ((n, F, k), l₁.map turnOf, l₂.map turnOf) = true ↔
      (1 ≤ n ∧ F.length = 6 ∧ (∀ face ∈ F, face.length = n ∧ ∀ row ∈ face, row.length = n ∧
        ∀ c ∈ row, c < 6) ∧ applyMoves l₁.reverse (solvedConfig n) = config (n, F, k)) ∧
      l₂.length ≤ k ∧ Solved (applyMoves l₂.reverse (config (n, F, k))) := by
  have hw : ∀ (l : List (Fin 3 × Fin n × Fin 3)) (a : Fin 3) (s : Bool) (u v : Fin n),
      walk n (l.map turnOf) (a, s, u, v) = applyMoves l.reverse (solvedConfig n) a s u v :=
    fun l a s u v => walk_posOf l (a, s, u, v)
  have hcat : applyMoves (l₂ ++ l₁).reverse (solvedConfig n) =
      applyMoves l₂.reverse (applyMoves l₁.reverse (solvedConfig n)) := by
    simp only [applyMoves, List.reverse_append, List.foldl_append]
  simp only [check, Bool.and_eq_true, valid_map_turnOf, true_and, decide_eq_true_eq,
    List.length_map, ← List.map_append]
  constructor
  · rintro ⟨hn, hF, hk, hc, hd⟩
    rw [cellsB_iff hF k] at hc
    have h₁ : applyMoves l₁.reverse (solvedConfig n) = config (n, F, k) := by
      funext a s u v
      rw [← hw, (hc a s u v).1]
    refine ⟨⟨hn, (shapeB_iff.1 hF).1, (shapeB_iff.1 hF).2, h₁⟩, Nat.le_of_lt_succ hk,
      fun a s => walk n ((l₂ ++ l₁).map turnOf) (a, s, 0, 0), ?_, fun a s u v => ?_⟩
    · rintro ⟨a, s⟩ ⟨b, t⟩ h
      simp only [distinctB, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not] at hd
      exact color_injective ((hd _ (mem_faces.2 ⟨a, s, rfl⟩) _
        (mem_faces.2 ⟨b, t, rfl⟩)).resolve_right fun h' => h' h)
    · rw [← h₁, ← hcat, ← hw, (hc a s u v).2]
  · rintro ⟨⟨hn, h₆, hF, h₁⟩, hk, col, hinj, hs⟩
    have hF := shapeB_iff.2 ⟨h₆, hF⟩
    rw [← h₁, ← hcat] at hs
    have hz : ∀ (a : Fin 3) (s : Bool),
        walk n ((l₂ ++ l₁).map turnOf) (a, s, 0, 0) = col a s :=
      fun a s => (hw _ a s ⟨0, hn⟩ ⟨0, hn⟩).trans (hs _ _ _ _)
    refine ⟨hn, hF, Nat.lt_succ_of_le hk,
      (cellsB_iff hF k _ _).2 fun a s u v => ⟨?_, ?_⟩, ?_⟩
    · rw [hw, h₁]
    · rw [hz, hw, hs]
    · simp only [distinctB, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not]
      intro d hd e he
      obtain ⟨a, s, rfl⟩ := mem_faces.1 hd
      obtain ⟨b, t, rfl⟩ := mem_faces.1 he
      by_cases h : ((a, s) : Fin 3 × Bool) = (b, t)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        exact Or.inl rfl
      · refine Or.inr ?_
        dsimp only
        rw [hz, hz]
        exact fun h' => h (hinj h')

/-- **Soundness.** A passing certificate gives a well-formed instance that can be solved within
its move budget. -/
private theorem check_sound {i : RubiksCubeInstance} {c : Certificate}
    (h : check (i, c) = true) : WellFormed i ∧ RubiksCubeFeasible i := by
  obtain ⟨n, F, k⟩ := i
  obtain ⟨w, v⟩ := c
  have h' := h
  simp only [check, Bool.and_eq_true] at h'
  obtain ⟨l₁, rfl⟩ := exists_moves_of_valid h'.2.2.1
  obtain ⟨l₂, rfl⟩ := exists_moves_of_valid h'.2.2.2.1
  obtain ⟨⟨hn, h₆, hF, h₁⟩, hk, hs⟩ := (check_iff l₁ l₂).1 h
  exact ⟨⟨hn, h₆, hF, l₁.reverse, h₁⟩, l₂.reverse, by simpa using hk, hs⟩

/-- **Completeness.** For one constant `c`, every well-formed instance that can be solved within
its move budget has a passing certificate with two lists of at most `c (n + 1)²` moves. -/
private theorem exists_certificate : ∃ c : ℕ, ∀ i : RubiksCubeInstance, WellFormed i →
    RubiksCubeFeasible i → ∃ l₁ l₂ : List (Fin 3 × Fin i.1 × Fin 3),
      l₁.length ≤ c * (i.1 + 1) ^ 2 ∧ l₂.length ≤ c * (i.1 + 1) ^ 2 ∧
        check (i, l₁.map turnOf, l₂.map turnOf) = true := by
  obtain ⟨c, hc⟩ := exists_short_moves_solvedConfig
  refine ⟨c, ?_⟩
  rintro ⟨n, F, k⟩ ⟨hn, h₆, hF, moves, hm⟩ ⟨moves', hk, hs⟩
  obtain ⟨⟨m₁, hm₁, h₁⟩, m, hm', h⟩ := hc n moves
  rw [hm] at h₁ h
  obtain ⟨m₂, hm₂, hk₂, hs₂⟩ : ∃ m₂ : List (Fin 3 × Fin n × Fin 3),
      m₂.length ≤ c * (n + 1) ^ 2 ∧ m₂.length ≤ k ∧
        Solved (applyMoves m₂ (config (n, F, k))) := by
    by_cases hkc : k ≤ c * (n + 1) ^ 2
    · exact ⟨moves', le_trans hk hkc, hk, hs⟩
    · exact ⟨m, hm', by omega, h ▸ ⟨fun a s => color (a, s, 0, 0),
        fun _ _ h' => color_injective h', fun _ _ _ _ => rfl⟩⟩
  exact ⟨m₁.reverse, m₂.reverse, by simpa using hm₁, by simpa using hm₂,
    (check_iff m₁.reverse m₂.reverse).2 ⟨⟨hn, h₆, hF, by rw [List.reverse_reverse, h₁]⟩,
      by simpa using hk₂, by rwa [List.reverse_reverse]⟩⟩

private theorem length_certificate_le {L : ℕ} (l₁ l₂ : List (Fin 3 × Fin n × Fin 3))
    (h₁ : l₁.length ≤ L) (h₂ : l₂.length ≤ L) :
    (bitEncode ((l₁.map turnOf, l₂.map turnOf) : Certificate)).length ≤
      3 * (L * (4 * n + 17)) + 1 := by
  have hm : ∀ m : Fin 3 × Fin n × Fin 3,
      (delimit (bitEncode (turnOf m))).length ≤ 4 * n + 17 := by
    rintro ⟨b, j, t⟩
    have hb : (b : ℕ).size ≤ 2 := Nat.size_le.2 (by omega)
    have hj : (j : ℕ).size ≤ n := Nat.size_le.2 (j.isLt.trans Nat.lt_two_pow_self)
    have ht : (t : ℕ).size ≤ 2 := Nat.size_le.2 (by omega)
    simp only [turnOf, PolyRaw.encode_pair, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode]
    omega
  have hl : ∀ l : List (Fin 3 × Fin n × Fin 3),
      (bitEncode (l.map turnOf)).length ≤ l.length * (4 * n + 17) := by
    intro l
    induction l with
    | nil => simp [PolyRaw.encode_nil]
    | cons m l ih =>
      rw [List.map_cons, PolyRaw.encode_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have := hm m
      omega
  rw [PolyRaw.encode_pair, List.length_append, length_delimit]
  have e₁ := (hl l₁).trans (Nat.mul_le_mul_right _ h₁)
  have e₂ := (hl l₂).trans (Nat.mul_le_mul_right _ h₂)
  omega

/-! ### The check takes polynomial time -/

open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul natSub const comp)

section

variable {α β δ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding δ]

private theorem polyAll {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw fun q : α × δ => p q.1 q.2) : PolyRaw fun a => (h a).all (p a) := by
  have hf := PolyRaw.listFlatMap (f := fun a d => if p a d then [] else [true]) hh
    (PolyRaw.ite hp (PolyRaw.nil (β := Bool)) (const [true]))
  refine (comp (pair (comp hf PolyRaw.length) (const 0)) PolyRaw.natEq).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff, List.all_eq_true]
  refine forall₂_congr fun d _ => ?_
  split_ifs with h <;> simp [h]

private theorem polyAnd {p q : α → Bool} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw fun a => p a && q a := PolyRaw.boolOp Bool.and hp hq

private theorem polyEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := comp (pair hf hg) PolyRaw.natEq

private theorem polyLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := comp (pair hf hg) PolyRaw.natLt

private theorem polyIteEq {f g : α → ℕ} {h k : α → β} (hf : PolyRaw f) (hg : PolyRaw g)
    (hh : PolyRaw h) (hk : PolyRaw k) : PolyRaw fun a => if f a = g a then h a else k a :=
  (PolyRaw.ite (polyEq hf hg) hh hk).congr fun a => by simp

private theorem polyNext {f : α → ℕ} (hf : PolyRaw f) : PolyRaw fun a => next (f a) :=
  polyIteEq hf (const 0) (const 1) (polyIteEq hf (const 1) (const 2) (const 0))

private theorem polyQuarter {N B : α → ℕ} {X : α → Pos} (hN : PolyRaw N) (hB : PolyRaw B)
    (hX : PolyRaw X) : PolyRaw fun a => quarter (N a) (B a) (X a) := by
  have h₁ := comp hX fst
  have h₂ := comp hX snd_fst
  have h₃ := comp (comp hX snd_snd) fst
  have h₄ := comp (comp hX snd_snd) snd
  have hr := natSub hN (const 1)
  exact polyIteEq h₁ hB (pair h₁ (pair h₂ (pair (natSub hr h₄) h₃)))
    (polyIteEq h₁ (polyNext hB) (pair (polyNext h₁) (pair h₂ (pair h₄ (natSub hr h₃))))
      (pair (polyNext hB) (pair ((PolyRaw.ite h₂ (const false) (const true)).congr fun a => by
        cases (X a).2.1 <;> rfl) (pair h₄ h₃))))

private theorem polyCoord {N B : α → ℕ} {X : α → Pos} (hN : PolyRaw N) (hB : PolyRaw B)
    (hX : PolyRaw X) : PolyRaw fun a => coord (N a) (B a) (X a) := by
  have h₁ := comp hX fst
  have h₂ := comp hX snd_fst
  have h₃ := comp (comp hX snd_snd) fst
  have h₄ := comp (comp hX snd_snd) snd
  exact polyIteEq h₁ hB (PolyRaw.ite h₂ (natSub hN (const 1)) (const 0))
    (polyIteEq h₁ (polyNext hB) h₄ h₃)

private theorem polyStep {N : α → ℕ} {X : α → Pos} {M : α → Turn} (hN : PolyRaw N)
    (hX : PolyRaw X) (hM : PolyRaw M) : PolyRaw fun a => step (N a) (X a) (M a) := by
  have hb := comp hM fst
  have hj := comp hM snd_fst
  have ht := comp hM snd_snd
  have h₁ := polyQuarter hN hb hX
  have h₂ := polyQuarter hN hb h₁
  exact polyIteEq (polyCoord hN hb hX) hj
    (polyIteEq ht (const 0) h₁ (polyIteEq ht (const 1) h₂ (polyQuarter hN hb h₂))) hX

end

/-- The coordinates of a position stay bounded by those of the start and `n`. -/
private theorem foldl_step_le (n : ℕ) (x : Pos) (w : List Turn) :
    (w.foldl (step n) x).1 ≤ x.1 + 2 ∧ (w.foldl (step n) x).2.2.1 ≤ n + x.2.2.1 + x.2.2.2 ∧
      (w.foldl (step n) x).2.2.2 ≤ n + x.2.2.1 + x.2.2.2 := by
  suffices h : ∀ (K L : ℕ) (y : Pos), 2 ≤ K → n ≤ L → y.1 ≤ K ∧ y.2.2.1 ≤ L ∧ y.2.2.2 ≤ L →
      (w.foldl (step n) y).1 ≤ K ∧ (w.foldl (step n) y).2.2.1 ≤ L ∧
        (w.foldl (step n) y).2.2.2 ≤ L from
    h _ _ x (by omega) (by omega) ⟨by omega, by omega, by omega⟩
  intro K L y hK hL
  have hq : ∀ (b : ℕ) (y : Pos), y.1 ≤ K ∧ y.2.2.1 ≤ L ∧ y.2.2.2 ≤ L →
      (quarter n b y).1 ≤ K ∧ (quarter n b y).2.2.1 ≤ L ∧ (quarter n b y).2.2.2 ≤ L := by
    intro b y hy
    have hn : ∀ a, next a ≤ 2 := fun a => by unfold next; split_ifs <;> omega
    have h₁ := hn b
    have h₂ := hn y.1
    unfold quarter
    split_ifs <;> dsimp only <;> omega
  induction w generalizing y with
  | nil => exact id
  | cons m w ih =>
    refine fun hy => ih _ ?_
    unfold step
    split_ifs
    exacts [hq _ _ hy, hq _ _ (hq _ _ hy), hq _ _ (hq _ _ (hq _ _ hy)), hy]

private theorem size_le_of_le {a b c d : ℕ} (h : a ≤ b + c + d) :
    a.size ≤ b.size + c.size + d.size + 2 := by
  refine Nat.size_le.2 (h.trans_lt ?_)
  have hb := Nat.lt_size_self b
  have hc := Nat.lt_size_self c
  have hd := Nat.lt_size_self d
  have h₁ : 2 ^ b.size ≤ 2 ^ (b.size + c.size + d.size) :=
    Nat.pow_le_pow_right two_pos (by omega)
  have h₂ : 2 ^ c.size ≤ 2 ^ (b.size + c.size + d.size) :=
    Nat.pow_le_pow_right two_pos (by omega)
  have h₃ : 2 ^ d.size ≤ 2 ^ (b.size + c.size + d.size) :=
    Nat.pow_le_pow_right two_pos (by omega)
  rw [pow_add _ _ 2]
  omega

private theorem length_bitEncode_state (n : ℕ) (x : Pos) :
    (bitEncode (n, x)).length =
      2 * n.size + 2 * x.1.size + 2 * x.2.2.1.size + x.2.2.2.size + 6 := by
  obtain ⟨a, s, u, v⟩ := x
  simp only [PolyRaw.encode_pair, PolyRaw.encode_bool, List.length_append, length_delimit,
    BinaryNatEncoding.length_bitEncode, List.length_singleton]
  omega

private theorem polyWalk {α : Type} [BitstringEncoding α] {N : α → ℕ} {W : α → List Turn}
    {X : α → Pos} (hN : PolyRaw N) (hW : PolyRaw W) (hX : PolyRaw X) :
    PolyRaw fun a => walk (N a) (W a) (X a) := by
  have hf : PolyRaw fun p : (ℕ × Pos) × Turn => ((p.1.1, step p.1.1 p.1.2 p.2) : ℕ × Pos) :=
    pair (comp fst fst) (polyStep (comp fst fst) (comp fst snd) snd)
  have hfold : ∀ (w : List Turn) (n : ℕ) (x : Pos),
      w.foldl (fun (c : ℕ × Pos) m => (c.1, step c.1 c.2 m)) (n, x) =
        (n, w.foldl (step n) x) := by
    intro w
    induction w with
    | nil => exact fun _ _ => rfl
    | cons m w ih => exact fun n x => ih n _
  have h := PolyRaw.foldl hf (Polynomial.C 10 * Polynomial.X + Polynomial.C 30) (by
    rintro ⟨n, x⟩ w
    obtain ⟨h₁, h₂, h₃⟩ := foldl_step_le n x w
    have e₁ := size_le_of_le (d := 0) h₁
    have e₂ := size_le_of_le h₂
    have e₃ := size_le_of_le h₃
    have hs2 : Nat.size 2 ≤ 2 := Nat.size_le.2 (by norm_num)
    have hs0 : Nat.size 0 = 0 := Nat.size_zero
    rw [hfold, PolyRaw.encode_pair ((n, x) : ℕ × Pos) w, List.length_append, length_delimit,
      length_bitEncode_state, length_bitEncode_state]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega)
  have h' : PolyRaw fun a => (W a).foldl (step (N a)) (X a) :=
    (comp (comp (pair (pair hN hX) hW) h) snd).congr fun a => by
      dsimp only
      rw [hfold]
  have h₁ := comp h' fst
  have h₂ := comp h' snd_fst
  exact natAdd (natMul (const 2) h₁) (PolyRaw.ite h₂ (const 0) (const 1))

private theorem polyValid : PolyRaw fun p : ℕ × Turn => validB p.1 p.2 := by
  have h₁ : PolyRaw fun p : ℕ × Turn => p.2.1 := snd_fst
  have h₂ : PolyRaw fun p : ℕ × Turn => p.2.2.1 := comp snd_snd fst
  have h₃ : PolyRaw fun p : ℕ × Turn => p.2.2.2 := comp snd_snd snd
  exact polyAnd (polyLt h₁ (const 3)) (polyAnd (polyLt h₂ fst) (polyLt h₃ (const 3)))

private theorem polyShape :
    PolyRaw fun p : ℕ × List (List (List ℕ)) => shapeB p.1 p.2 := by
  refine polyAnd (polyEq (comp snd PolyRaw.length) (const 6)) (polyAll
    (p := fun (p : ℕ × List (List (List ℕ))) (face : List (List ℕ)) =>
      decide (face.length = p.1) && face.all fun row =>
        decide (row.length = p.1) && row.all fun c => decide (c < 6)) snd ?_)
  refine polyAnd (polyEq (comp snd PolyRaw.length) (comp fst fst)) (polyAll
    (p := fun (p : (ℕ × List (List (List ℕ))) × List (List ℕ)) (row : List ℕ) =>
      decide (row.length = p.1.1) && row.all fun c => decide (c < 6)) snd ?_)
  exact polyAnd (polyEq (comp snd PolyRaw.length) (comp (comp fst fst) fst)) (polyAll
    (p := fun (_ : ((ℕ × List (List (List ℕ))) × List (List ℕ)) × List ℕ) (c : ℕ) =>
      decide (c < 6)) snd (polyLt snd (const 6)))

private theorem polyCells : PolyRaw fun p : ℕ × List (List (List ℕ)) × List Turn × List Turn =>
    cellsB p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  refine polyAll (p := fun (p : ℕ × List (List (List ℕ)) × List Turn × List Turn)
    (fd : List (List ℕ) × ℕ × Bool) => fd.1.zipIdx.all fun ru => ru.1.zipIdx.all fun cv =>
      decide (cv.1 = walk p.1 p.2.2.1 (fd.2.1, fd.2.2, ru.2, cv.2)) &&
        decide (walk p.1 p.2.2.2 (fd.2.1, fd.2.2, ru.2, cv.2) =
          walk p.1 p.2.2.2 (fd.2.1, fd.2.2, 0, 0)))
    (comp (pair snd_fst (const faces)) PolyRaw.zip) ?_
  refine polyAll (p := fun (p : (ℕ × List (List (List ℕ)) × List Turn × List Turn) ×
    (List (List ℕ) × ℕ × Bool)) (ru : List ℕ × ℕ) => ru.1.zipIdx.all fun cv =>
      decide (cv.1 = walk p.1.1 p.1.2.2.1 (p.2.2.1, p.2.2.2, ru.2, cv.2)) &&
        decide (walk p.1.1 p.1.2.2.2 (p.2.2.1, p.2.2.2, ru.2, cv.2) =
          walk p.1.1 p.1.2.2.2 (p.2.2.1, p.2.2.2, 0, 0)))
    (comp snd_fst PolyRaw.zipIdx) ?_
  refine polyAll (p := fun (p : ((ℕ × List (List (List ℕ)) × List Turn × List Turn) ×
    (List (List ℕ) × ℕ × Bool)) × (List ℕ × ℕ)) (cv : ℕ × ℕ) =>
      decide (cv.1 = walk p.1.1.1 p.1.1.2.2.1 (p.1.2.2.1, p.1.2.2.2, p.2.2, cv.2)) &&
        decide (walk p.1.1.1 p.1.1.2.2.2 (p.1.2.2.1, p.1.2.2.2, p.2.2, cv.2) =
          walk p.1.1.1 p.1.1.2.2.2 (p.1.2.2.1, p.1.2.2.2, 0, 0)))
    (comp snd_fst PolyRaw.zipIdx) ?_
  have hp : PolyRaw fun a : (((ℕ × List (List (List ℕ)) × List Turn × List Turn) ×
      (List (List ℕ) × ℕ × Bool)) × (List ℕ × ℕ)) × (ℕ × ℕ) => a.1.1.1 :=
    comp (comp fst fst) fst
  have hd : PolyRaw fun a : (((ℕ × List (List (List ℕ)) × List Turn × List Turn) ×
      (List (List ℕ) × ℕ × Bool)) × (List ℕ × ℕ)) × (ℕ × ℕ) => a.1.1.2.2 :=
    comp (comp (comp fst fst) snd) snd
  have hu : PolyRaw fun a : (((ℕ × List (List (List ℕ)) × List Turn × List Turn) ×
      (List (List ℕ) × ℕ × Bool)) × (List ℕ × ℕ)) × (ℕ × ℕ) => a.1.2.2 :=
    comp (comp fst snd) snd
  have hN := comp hp fst
  have hw := comp (comp hp snd_snd) fst
  have hv := comp (comp hp snd_snd) snd
  have hx := pair (comp hd fst) (pair (comp hd snd) (pair hu snd_snd))
  have h₀ := pair (comp hd fst) (pair (comp hd snd) (pair (const 0) (const 0)))
  exact polyAnd (polyEq snd_fst (polyWalk hN hw hx))
    (polyEq (polyWalk hN hv hx) (polyWalk hN hv h₀))

private theorem polyDistinct : PolyRaw fun p : ℕ × List Turn => distinctB p.1 p.2 := by
  refine polyAll (p := fun (p : ℕ × List Turn) (d : ℕ × Bool) => faces.all fun e =>
    decide (color (d.1, d.2, 0, 0) = color (e.1, e.2, 0, 0)) ||
      !decide (walk p.1 p.2 (d.1, d.2, 0, 0) = walk p.1 p.2 (e.1, e.2, 0, 0))) (const faces) ?_
  refine polyAll (p := fun (p : (ℕ × List Turn) × (ℕ × Bool)) (e : ℕ × Bool) =>
    decide (color (p.2.1, p.2.2, 0, 0) = color (e.1, e.2, 0, 0)) ||
      !decide (walk p.1.1 p.1.2 (p.2.1, p.2.2, 0, 0) = walk p.1.1 p.1.2 (e.1, e.2, 0, 0)))
    (const faces) ?_
  have hN : PolyRaw fun a : ((ℕ × List Turn) × (ℕ × Bool)) × (ℕ × Bool) => a.1.1.1 :=
    comp (comp fst fst) fst
  have hw : PolyRaw fun a : ((ℕ × List Turn) × (ℕ × Bool)) × (ℕ × Bool) => a.1.1.2 :=
    comp (comp fst fst) snd
  have hd₁ : PolyRaw fun a : ((ℕ × List Turn) × (ℕ × Bool)) × (ℕ × Bool) => a.1.2.1 :=
    comp (comp fst snd) fst
  have hd₂ : PolyRaw fun a : ((ℕ × List Turn) × (ℕ × Bool)) × (ℕ × Bool) => a.1.2.2 :=
    comp (comp fst snd) snd
  have he₁ : PolyRaw fun a : ((ℕ × List Turn) × (ℕ × Bool)) × (ℕ × Bool) => a.2.1 := snd_fst
  have he₂ : PolyRaw fun a : ((ℕ × List Turn) × (ℕ × Bool)) × (ℕ × Bool) => a.2.2 := snd_snd
  have h₀ : PolyRaw fun _ : ((ℕ × List Turn) × (ℕ × Bool)) × (ℕ × Bool) => ((0, 0) : ℕ × ℕ) :=
    const _
  exact PolyRaw.boolOp (fun a b => a || !b)
    (polyEq (natAdd (natMul (const 2) hd₁) (PolyRaw.ite hd₂ (const 0) (const 1)))
      (natAdd (natMul (const 2) he₁) (PolyRaw.ite he₂ (const 0) (const 1))))
    (polyEq (polyWalk hN hw (pair hd₁ (pair hd₂ h₀))) (polyWalk hN hw (pair he₁ (pair he₂ h₀))))

private theorem polyCheck : PolyRaw check := by
  have hn : PolyRaw fun p : RubiksCubeInstance × Certificate => p.1.1 := comp fst fst
  have hF : PolyRaw fun p : RubiksCubeInstance × Certificate => p.1.2.1 :=
    comp (comp fst snd) fst
  have hk : PolyRaw fun p : RubiksCubeInstance × Certificate => p.1.2.2 :=
    comp (comp fst snd) snd
  have hw : PolyRaw fun p : RubiksCubeInstance × Certificate => p.2.1 := snd_fst
  have hv : PolyRaw fun p : RubiksCubeInstance × Certificate => p.2.2 := snd_snd
  have hvw := PolyRaw.append hv hw
  have hval : PolyRaw fun q : (RubiksCubeInstance × Certificate) × Turn => validB q.1.1.1 q.2 :=
    comp (pair (comp fst hn) snd) polyValid
  have hs := comp (pair hn hF) polyShape
  have hc := comp (pair hn (pair hF (pair hw hvw))) polyCells
  have hd := comp (pair hn hvw) polyDistinct
  have h₁ : PolyRaw fun p : RubiksCubeInstance × Certificate => p.2.1.all (validB p.1.1) :=
    polyAll (p := fun p : RubiksCubeInstance × Certificate => validB p.1.1) hw hval
  have h₂ : PolyRaw fun p : RubiksCubeInstance × Certificate => p.2.2.all (validB p.1.1) :=
    polyAll (p := fun p : RubiksCubeInstance × Certificate => validB p.1.1) hv hval
  have h₃ : PolyRaw fun p : RubiksCubeInstance × Certificate =>
      decide (p.2.2.length < p.1.2.2 + 1) :=
    polyLt (comp hv PolyRaw.length) (natAdd hk (const 1))
  exact polyAnd (polyLt (const 0) hn) (polyAnd hs (polyAnd h₁ (polyAnd h₂ (polyAnd h₃
    (polyAnd hc hd)))))

/-! ### The verifier on bit strings -/

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := RubiksCubeInstance × Certificate) (delimit q.1 ++ q.2)).elim false check

private theorem polyVerify : IsPolyTime verify := by
  have hn := polyDecodable_nat
  have cn := polyCanonical_nat
  have hm : PolyDecodable Turn := polyDecodable_prod hn (polyDecodable_prod hn hn)
  have cm : PolyCanonical Turn := polyCanonical_prod cn (polyCanonical_prod cn cn)
  have hd : PolyDecodable (RubiksCubeInstance × Certificate) :=
    polyDecodable_prod (polyDecodable_prod hn (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list (polyDecodable_list hn))) hn))
      (polyDecodable_prod (polyDecodable_list hm) (polyDecodable_list hm))
  have cd : PolyCanonical (RubiksCubeInstance × Certificate) :=
    polyCanonical_prod (polyCanonical_prod cn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list (polyCanonical_list cn))) cn))
      (polyCanonical_prod (polyCanonical_list cm) (polyCanonical_list cm))
  have hq : PolyRaw fun q : List Bool × List Bool => delimit q.1 ++ q.2 :=
    PolyRaw.append (comp fst (PolyRaw.of_bits polyDelimit)) snd
  exact (comp hq (PolyRaw.of_bits (PolyRaw.decodeElim cd hd polyCheck false))).isPolyTime

private theorem decode_delimit_append {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x w : List Bool} {a : α} {b : β} (ha : bitDecode x = some a) (hb : bitDecode w = some b) :
    bitDecode (delimit x ++ w) = some (a, b) := by
  have h : (bitDecode (α := α × β) (delimit x ++ w)).isSome = true := by
    rw [decode_pair_isSome]
    simp [ha, hb]
  obtain ⟨⟨a', b'⟩, hab⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hab
  rw [firstFrame_delimit, ha, Option.some.injEq] at h₁
  rw [afterFrame_delimit, hb, Option.some.injEq] at h₂
  rw [hab, h₁, h₂]

private theorem verify_eq_true {x w : List Bool} : verify (x, w) = true ↔
    ∃ (i : RubiksCubeInstance) (c : Certificate), bitDecode x = some i ∧ bitDecode w = some c ∧
      check (i, c) = true := by
  unfold verify
  constructor
  · intro h
    cases hd : bitDecode (α := RubiksCubeInstance × Certificate) (delimit x ++ w) with
    | none => simp [hd] at h
    | some p =>
      obtain ⟨i, c⟩ := p
      obtain ⟨hi, hc⟩ := decode_pair_fields hd
      rw [firstFrame_delimit] at hi
      rw [afterFrame_delimit] at hc
      exact ⟨i, c, hi, hc, by simpa [hd] using h⟩
  · rintro ⟨i, c, hi, hc, h⟩
    simpa [decode_delimit_append hi hc] using h

private theorem side_le_length {x : List Bool} {i : RubiksCubeInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) : i.1 ≤ x.length := by
  obtain ⟨n, F, k⟩ := i
  obtain ⟨-, h₆, hF, -⟩ := hw
  obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts hx
  obtain ⟨q, t, rfl, hq, -⟩ := decoded_pair_parts hr
  have hs := sum_le_of_decode List.length (fun a y h => decoded_list_length_le h) hq
  match F, h₆ with
  | f :: F, _ =>
    have h₁ := (hF f List.mem_cons_self).1
    dsimp only at h₁ ⊢
    simp only [List.map_cons, List.sum_cons] at hs
    simp only [List.length_append, length_delimit]
    omega

/-- **RUBIK'S CUBE (n × n × n, Slice Turn Metric) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem rubiksCube_mem_NP :
    rubiksCubeDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨c, hc⟩ := exists_certificate
  refine ⟨Polynomial.C (51 * c + 1) * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  rw [rubiksCubeDec]
  cases hx : bitDecode (α := RubiksCubeInstance) x with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and, verify_eq_true, hx,
      reduceCtorEq, false_and, exists_false, not_false_eq_true, implies_true]
  | some i =>
    simp only [decide_eq_true_eq, verify_eq_true, hx, Option.some.injEq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨l₁, l₂, h₁, h₂, h⟩ := hc i hw hf
      refine ⟨bitEncode ((l₁.map turnOf, l₂.map turnOf) : Certificate), ?_, i, _, rfl,
        bitDecode_bitEncode _, h⟩
      have hn := side_le_length hx hw
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      calc _ ≤ 3 * (c * (i.1 + 1) ^ 2 * (4 * i.1 + 17)) + 1 := length_certificate_le l₁ l₂ h₁ h₂
        _ ≤ 3 * (c * (x.length + 1) ^ 2 * (17 * (x.length + 1))) + 1 * (x.length + 1) ^ 3 := by
          gcongr
          · omega
          · rw [one_mul]
            exact Nat.one_le_pow _ _ (Nat.succ_pos _)
        _ = (51 * c + 1) * (x.length + 1) ^ 3 := by ring
    · rintro ⟨w, -, _, c, rfl, -, h⟩
      exact check_sound h

end MetaMathlibExt.Complexity.NPComplete.RubiksCube
