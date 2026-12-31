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
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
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
* `polyCheck`: the check, on decoded instances and certificates, takes polynomial time.
* `rubiksCube_mem_NP`: RUBIK'S CUBE (n × n × n, Slice Turn Metric) belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RubiksCube

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop (PolyDecodable polyDecodable_nat
  polyDecodable_prod polyDecodable_list)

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

/-- The axis and the sign of each of the six faces. -/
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

/-- On the sticker with coordinates `i` and `j` of the face `d`, `w` brings the colour that `F`
lists (a missing entry counts as `0`), and `v` brings the colour that it brings to the first sticker
of the face. -/
private def cellB (n : ℕ) (F : List (List (List ℕ))) (w v : List Turn) (d : ℕ × Bool)
    (i j : ℕ) : Bool :=
  decide (((F.getD (2 * d.1 + if d.2 then 0 else 1) []).getD i []).getD j 0 =
      walk n w (d.1, d.2, i, j)) &&
    decide (walk n v (d.1, d.2, i, j) = walk n v (d.1, d.2, 0, 0))

/-- `v` brings different colours to the first stickers of the faces `d` and `e`, if `d ≠ e`. -/
private def distinctB (n : ℕ) (v : List Turn) (d e : ℕ × Bool) : Bool :=
  decide (d = e) || !decide (walk n v (d.1, d.2, 0, 0) = walk n v (e.1, e.2, 0, 0))

/-- The check of a certificate `(w, v)` against an instance `(n, F, k)`. The coordinates of the
stickers run over the numbers below the length of the first face. -/
private def check (p : RubiksCubeInstance × Certificate) : Bool :=
  decide (0 < p.1.1) && shapeB p.1.1 p.1.2.1 && p.2.1.all (validB p.1.1) &&
    p.2.2.all (validB p.1.1) && decide (p.2.2.length < p.1.2.2 + 1) &&
    (faces.all fun d => (List.range (p.1.2.1.headD []).length).all fun i =>
      (List.range (p.1.2.1.headD []).length).all fun j =>
        cellB p.1.1 p.1.2.1 p.2.1 (p.2.2 ++ p.2.1) d i j) &&
    faces.all fun d => faces.all fun e => distinctB p.1.1 (p.2.2 ++ p.2.1) d e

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

private theorem all_faces {p : ℕ × Bool → Bool} :
    faces.all p = true ↔ ∀ (a : Fin 3) (s : Bool), p (a, s) = true := by
  simp [faces, Fin.forall_fin_succ]
  tauto

private theorem all_range {p : ℕ → Bool} :
    (List.range n).all p = true ↔ ∀ i : Fin n, p i = true := by
  simp [Fin.forall_iff]

private theorem headD_mem {F : List (List (List ℕ))} (h : F.length = 6) : F.headD [] ∈ F := by
  cases F <;> simp at h ⊢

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
  have hcat : applyMoves (l₂ ++ l₁).reverse (solvedConfig n) =
      applyMoves l₂.reverse (applyMoves l₁.reverse (solvedConfig n)) := by
    simp only [applyMoves, List.reverse_append, List.foldl_append]
  simp only [check, Bool.and_eq_true, valid_map_turnOf, and_true, decide_eq_true_eq,
    List.length_map, ← List.map_append, shapeB_iff, Nat.lt_succ_iff, and_assoc]
  refine and_congr_right fun hn => and_congr_right fun h₆ => and_congr_right fun hF => ?_
  have : NeZero n := ⟨by omega⟩
  have hw (l : List (Fin 3 × Fin n × Fin 3)) (a : Fin 3) (s : Bool) (u v : Fin n) :
      walk n (l.map turnOf) (a, s, u, v) = applyMoves l.reverse (solvedConfig n) a s u v :=
    walk_posOf l (a, s, u, v)
  have hz (l : List (Fin 3 × Fin n × Fin 3)) (a : Fin 3) (s : Bool) :
      walk n (l.map turnOf) (a, s, 0, 0) = applyMoves l.reverse (solvedConfig n) a s 0 0 := by
    simpa using hw l a s 0 0
  simp only [(hF _ (headD_mem h₆)).1, all_faces, all_range, cellB, distinctB, hw, hz, hcat,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨hk, hc, hd⟩
    have h₁ : applyMoves l₁.reverse (solvedConfig n) = config (n, F, k) := by
      funext a s u v
      exact (hc a s u v).1.symm
    rw [h₁] at hc hd
    exact ⟨h₁, hk, _, fun x y h => by simpa [Prod.ext_iff, Fin.ext_iff] using
      (hd x.1 x.2 y.1 y.2).resolve_right (not_not.2 h), fun a s u v => (hc a s u v).2⟩
  · rintro ⟨h₁, hk, col, hinj, hs⟩
    rw [h₁]
    simp only [hs, and_true]
    refine ⟨hk, fun a s u v => rfl, fun a s b t => ?_⟩
    by_cases h : ((a, s) : Fin 3 × Bool) = (b, t)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact .inl rfl
    · exact .inr fun h' => h (hinj h')

/-- **Soundness.** A passing certificate gives a well-formed instance that can be solved within
its move budget. -/
private theorem check_sound {i : RubiksCubeInstance} {c : Certificate}
    (h : check (i, c) = true) : WellFormed i ∧ RubiksCubeFeasible i := by
  obtain ⟨n, F, k⟩ := i
  obtain ⟨w, v⟩ := c
  have h' := h
  simp only [check, Bool.and_eq_true] at h'
  obtain ⟨l₁, rfl⟩ := exists_moves_of_valid h'.1.1.1.1.2
  obtain ⟨l₂, rfl⟩ := exists_moves_of_valid h'.1.1.1.2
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

/-- The certificate of two lists of at most `L` moves of the `n × n × n` cube has an encoding of
length at most `3 L (4 n + 17) + 1`. -/
private theorem length_certificate_le {L : ℕ} (l₁ l₂ : List (Fin 3 × Fin n × Fin 3))
    (h₁ : l₁.length ≤ L) (h₂ : l₂.length ≤ L) :
    (bitEncode ((l₁.map turnOf, l₂.map turnOf) : Certificate)).length ≤
      3 * (L * (4 * n + 17)) + 1 := by
  have hl (l : List (Fin 3 × Fin n × Fin 3)) (h : l.length ≤ L) :
      (bitEncode (l.map turnOf)).length ≤ L * (4 * n + 17) := by
    refine (PolyRaw.length_encode_list_le _ (2 * n + 8) fun x hx => ?_).trans
      (Nat.mul_le_mul (by simpa using h) (by omega))
    obtain ⟨⟨b, j, t⟩, -, rfl⟩ := List.mem_map.1 hx
    have hb : (b : ℕ).size ≤ 2 := Nat.size_le.2 (by omega)
    have hj : (j : ℕ).size ≤ n := Nat.size_le.2 (j.isLt.trans Nat.lt_two_pow_self)
    have ht : (t : ℕ).size ≤ 2 := Nat.size_le.2 (by omega)
    simp only [turnOf, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have e₁ := hl l₁ h₁
  have e₂ := hl l₂ h₂
  rw [PolyRaw.length_encode_prod]
  dsimp only
  omega

/-! ### The check takes polynomial time -/

section

variable {α : Type} [BitstringEncoding α] {N B : α → ℕ}

@[local fun_prop]
private theorem polyNext (hB : PolyRaw B) : PolyRaw fun a => next (B a) := by
  unfold next
  fun_prop

@[local fun_prop]
private theorem polyQuarter {X : α → Pos} (hN : PolyRaw N) (hB : PolyRaw B)
    (hX : PolyRaw X) : PolyRaw fun a => quarter (N a) (B a) (X a) := by
  unfold quarter
  fun_prop

@[local fun_prop]
private theorem polyStep {X : α → Pos} {M : α → Turn} (hN : PolyRaw N) (hX : PolyRaw X)
    (hM : PolyRaw M) : PolyRaw fun a => step (N a) (X a) (M a) := by
  unfold step coord
  fun_prop

/-- If `2 ≤ M` and `n ≤ M`, then a position whose axis and two coordinates are at most `M` keeps
them at most `M` when it is followed back through moves of the `n × n × n` cube. -/
private theorem foldl_step_le {n M : ℕ} (h₂ : 2 ≤ M) (hn : n ≤ M) (w : List Turn) (x : Pos)
    (hx : x.1 ≤ M ∧ x.2.2.1 ≤ M ∧ x.2.2.2 ≤ M) :
    (w.foldl (step n) x).1 ≤ M ∧ (w.foldl (step n) x).2.2.1 ≤ M ∧
      (w.foldl (step n) x).2.2.2 ≤ M := by
  have hq (b : ℕ) (y : Pos) (hy : y.1 ≤ M ∧ y.2.2.1 ≤ M ∧ y.2.2.2 ≤ M) :
      (quarter n b y).1 ≤ M ∧ (quarter n b y).2.2.1 ≤ M ∧ (quarter n b y).2.2.2 ≤ M := by
    have hs (a : ℕ) : next a ≤ M := by unfold next; split_ifs <;> omega
    have h₁ := hs b
    have h₂ := hs y.1
    unfold quarter
    split_ifs <;> dsimp only <;> omega
  induction w generalizing x with
  | nil => exact hx
  | cons m w ih =>
    refine ih _ ?_
    unfold step
    split_ifs
    exacts [hq _ _ hx, hq _ _ (hq _ _ hx), hq _ _ (hq _ _ (hq _ _ hx)), hx]

@[local fun_prop]
private theorem polyWalk {W : α → List Turn} {X : α → Pos} (hN : PolyRaw N)
    (hW : PolyRaw W) (hX : PolyRaw X) : PolyRaw fun a => walk (N a) (W a) (X a) := by
  have h : PolyRaw fun p : ℕ × Pos × List Turn => p.2.2.foldl (step p.1) p.2.1 := by
    refine PolyRaw.foldl_ctx (c := fun p : ℕ × Pos × List Turn => p.2.1) (l := fun p => p.2.2)
      (f := fun q => step q.1.1 q.2.1 q.2.2) (by fun_prop) (by fun_prop) (by fun_prop)
      (Polynomial.C 5 * Polynomial.X + Polynomial.C 35) ?_
    rintro ⟨n, ⟨a, s, u, v⟩, w⟩ j
    change (bitEncode ((w.take j).foldl (step n) (a, s, u, v))).length ≤ _
    obtain ⟨h₁, h₂, h₃⟩ := foldl_step_le (n := n) (M := n + a + u + v + 2) (by omega) (by omega)
      (w.take j) (a, s, u, v) (by dsimp only; omega)
    have e₁ := Nat.size_le_size h₁
    have e₂ := Nat.size_le_size h₂
    have e₃ := Nat.size_le_size h₃
    have hM₁ := PolyRaw.length_encode_add_le (n + a + u + v) 2
    have hM₂ := PolyRaw.length_encode_add_le (n + a + u) v
    have hM₃ := PolyRaw.length_encode_add_le (n + a) u
    have hM₄ := PolyRaw.length_encode_add_le n a
    have hs : Nat.size 2 ≤ 2 := Nat.size_le.2 (by norm_num)
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode, PolyRaw.encode_bool,
      List.length_singleton, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at *
    omega
  have h' := PolyRaw.comp (hN.pair (hX.pair hW)) h
  unfold walk color
  fun_prop

private theorem polyCheck : PolyRaw check := by
  unfold check shapeB validB cellB distinctB
  fun_prop

end

/-! ### Membership -/

/-- The side of a well-formed instance is at most the length of the encoding of the instance. -/
private theorem side_le_length {i : RubiksCubeInstance} (hw : WellFormed i) :
    i.1 ≤ (bitEncode i).length := by
  obtain ⟨n, F, k⟩ := i
  obtain ⟨-, h₆, hF, -⟩ := hw
  have hm := headD_mem h₆
  have h₁ := PolyRaw.length_le_encode_list (F.headD [])
  have h₂ := PolyRaw.length_encode_mem_le hm
  rw [(hF _ hm).1] at h₁
  simp only [PolyRaw.length_encode_prod] at *
  omega

/-- **RUBIK'S CUBE (n × n × n, Slice Turn Metric) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem rubiksCube_mem_NP :
    rubiksCubeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨c, hc⟩ := exists_certificate
  have hn := polyDecodable_nat
  have cn := polyCanonical_nat
  have hm : PolyDecodable (List Turn) :=
    polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hn))
  have cm : PolyCanonical (List Turn) :=
    polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn))
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list (polyCanonical_list cn))) cn))
    (polyDecodable_prod hn (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list (polyDecodable_list hn))) hn))
    (polyCanonical_prod cm cm) (polyDecodable_prod hm hm)
    (P := fun i => WellFormed i ∧ RubiksCubeFeasible i) (fun x => ?_) polyCheck
    (fun _ _ => check_sound)
    (3 * (Polynomial.C c * (Polynomial.X + 1) ^ 2 * (4 * Polynomial.X + 17)) + 1) ?_
  · unfold rubiksCubeDec
    split <;> simp_all
  · rintro i ⟨hw, hf⟩
    obtain ⟨l₁, l₂, h₁, h₂, h⟩ := hc i hw hf
    refine ⟨_, h, (length_certificate_le l₁ l₂ h₁ h₂).trans ?_⟩
    have := side_le_length hw
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    gcongr

end MetaMathlibExt.Complexity.NPComplete.RubiksCube
