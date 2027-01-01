/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HerugolfDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# HERUGOLF belongs to NP

This module proves `herugolf_mem_NP`: HERUGOLF belongs to NP.

A certificate lists the balls in the order of `balls`, each with its shots and its state after the
last of them. A shot gives the state of the ball before it (its cell and the length of the shot)
and a direction, so that comparing two lists of states checks that the shots follow one another
(`run_eq`). The check lists the covered cells and tests the rules on them. It rejects a shot longer
than the height and width of the board together, so that it can list the cells of a shot although
the numbers on the balls are written in binary.

`mem_NP_of_polyRaw` turns the check on decoded values into membership in NP: `sound` and `complete`
relate it to the rules, and `polyCheck` shows that it runs in polynomial time.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.Herugolf

private abbrev Inst := HerugolfInstance

/-- The state of a ball between two shots: its cell and the length of its next shot. -/
private abbrev State := (ℕ × ℕ) × ℕ

/-- A shot of a certificate: the state before it and its direction (`0` to `3`, as in `dir`). -/
private abbrev Shot := State × ℕ

/-- A certificate entry: the cell of a ball, its shots and its state after the last of them. -/
private abbrev Entry := (ℕ × ℕ) × List Shot × State

/-- The direction of `dir` that a number stands for; every number from `3` on stands for `3`. -/
private def dirOf (d : ℕ) : Fin 4 :=
  if d = 0 then 0 else if d = 1 then 1 else if d = 2 then 2 else 3

/-- The cell `m` steps from `p` in the direction `dirOf d`, with truncated subtraction. -/
private def move (p : ℕ × ℕ) (m d : ℕ) : ℕ × ℕ :=
  if d = 0 then (p.1 + m, p.2) else if d = 1 then (p.1 - m, p.2)
  else if d = 2 then (p.1, p.2 + m) else (p.1, p.2 - m)

/-- The state after a shot. -/
private def next (s : Shot) : State := (move s.1.1 s.1.2 s.2, s.1.2 - 1)

/-- The shot is no longer than the height and width of the board together; a shot to the left does
not pass the left edge, and a shot up does not pass the upper edge. -/
private def fits (i : Inst) (s : Shot) : Bool :=
  decide (s.1.2 ≤ i.length + width i) && (!decide (s.2 = 1) || decide (s.1.2 ≤ s.1.1.1)) &&
    (decide (s.2 < 3) || decide (s.1.2 ≤ s.1.1.2))

/-- The cells a shot covers, in order, cut off after as many cells as the height and width of the
board together. The length of the shot is a binary number, so the list is a prefix of a list whose
length the board gives. -/
private def cover (i : Inst) (s : Shot) : List (ℕ × ℕ) :=
  ((List.range (i.map List.length ++ i.headD []).length).take s.1.2).map fun t =>
    move s.1.1 (t + 1) s.2

/-- The shots of the entry `e` start from its cell with the number of the ball there, each one
from the state after the one before it, and end in the last state of `e`; they follow the rules for
one ball. -/
private def entryOk (i : Inst) (e : Entry) : Bool :=
  decide (e.2.1.map Prod.fst ++ [e.2.2] = (e.1, code i e.1 - 2) :: e.2.1.map next) &&
    e.2.1.all (fits i) &&
    (!e.2.1.isEmpty && decide (e.2.1.length ≤ code i e.1 - 2) &&
      ((e.2.1.flatMap (cover i)).all fun q => decide (q.1 < width i) && decide (q.2 < i.length)) &&
      (e.2.1.all fun s => !decide ((next s).1 ∈ water i)) && decide (e.2.2.1 ∈ holes i) &&
      (e.2.1.flatMap (cover i)).dropLast.all fun q =>
        !decide (q ∈ holes i) && !decide (q ∈ balls i))

/-- The verifier's check on a decoded board and a decoded certificate: the board is well-formed,
the entries are on the balls in the order of `balls` and pass `entryOk`, the cells of the balls and
the covered cells are pairwise distinct, and every hole is the last cell of some entry. -/
private def check (i : Inst) (G : List Entry) : Bool :=
  decide (0 < i.length) && decide (0 < width i) && i.all (fun r => decide (r.length = width i)) &&
    decide (G.map Prod.fst = balls i) && G.all (entryOk i) &&
    decide (G.flatMap fun e => e.1 :: e.2.1.flatMap (cover i)).Nodup &&
    (holes i).all fun q => G.any fun e => decide (e.2.2.1 = q)

/-! ### Shots of the certificate against shots of the board -/

/-- The directions of the shots. -/
private def dirs (S : List Shot) : List (Fin 4) := S.map fun s => dirOf s.2

private theorem cell_injective : Function.Injective cell :=
  Prod.map_injective.2 ⟨Nat.cast_injective, Nat.cast_injective⟩

/-- `move` is `step` when `m` is at most the first coordinate of `p` for a move to the left, and at
most the second coordinate of `p` for a move up. -/
private theorem cell_move {p : ℕ × ℕ} {m d : ℕ} (h₁ : d = 1 → m ≤ p.1) (h₃ : 3 ≤ d → m ≤ p.2) :
    cell (move p m d) = step (cell p) m (dirOf d) := by
  unfold move dirOf
  split_ifs <;> ext <;> simp [step, cell, dir] <;> omega

/-- The cells of a shot, as steps from its start. -/
private theorem shot_eq (p : ℤ × ℤ) (ℓ : ℕ) (d : Fin 4) :
    shot p ℓ d = (List.range ℓ).map fun t => step p (t + 1) d := by
  simp [shot, step, List.map_eq_flatMap, List.flatMap_assoc]

/-- `cover` lists the cells of a shot that passes `fits`. -/
private theorem map_cover {i : Inst} {s : Shot} (h : fits i s = true) :
    (cover i s).map cell = shot (cell s.1.1) s.1.2 (dirOf s.2) := by
  simp only [fits, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at h
  rw [shot_eq, cover, List.take_range, List.map_map, Nat.min_eq_left (by simpa [width] using h.1.1)]
  refine List.map_congr_left fun t ht => ?_
  have := List.mem_range.1 ht
  exact cell_move (by omega) (by omega)

/-- The stops and the covered cells of shots that pass `fits` and follow one another from the
state `(p, ℓ)` to the state `e`. -/
private theorem run_eq {i : Inst} {e : State} : ∀ {S : List Shot} {p : ℕ × ℕ} {ℓ : ℕ},
    S.map Prod.fst ++ [e] = (p, ℓ) :: S.map next → (∀ s ∈ S, fits i s = true) →
    stops (cell p) ℓ (dirs S) = (S.map next).map (fun s => cell s.1) ∧
      path (cell p) ℓ (dirs S) = (S.flatMap (cover i)).map cell
  | [], _, _, _, _ => ⟨rfl, rfl⟩
  | ((p, ℓ), d) :: S, _, _, h, hf => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨h₀, h⟩ := h
    cases h₀
    have hs := hf _ List.mem_cons_self
    obtain ⟨h₁, h₂⟩ := run_eq h fun s hs => hf s (List.mem_cons_of_mem _ hs)
    have hc := map_cover hs
    simp only [fits, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at hs
    have hm : cell (move p ℓ d) = step (cell p) ℓ (dirOf d) := cell_move (by omega) (by omega)
    rw [hm] at h₁ h₂
    simp only [dirs, List.map_cons, stops, path, List.flatMap_cons, List.map_append] at *
    exact ⟨by rw [h₁]; simp [next, hm], by rw [h₂, hc]⟩

/-- The last of one or more shots that pass `fits` and follow one another from the state `(p, ℓ)`
to the state `e` stops on the cell of `e`. -/
private theorem last_stop {i : Inst} {S : List Shot} {p : ℕ × ℕ} {ℓ : ℕ} {e : State}
    (h : S.map Prod.fst ++ [e] = (p, ℓ) :: S.map next) (hf : ∀ s ∈ S, fits i s = true)
    (hS : S ≠ []) : (stops (cell p) ℓ (dirs S)).getLast? = some (cell e.1) := by
  have hl := congrArg List.getLast? h
  rw [List.getLast?_concat, List.getLast?_cons_of_ne_nil (by simpa using hS)] at hl
  rw [(run_eq h hf).1, List.getLast?_map, ← hl, Option.map_some]

/-- For shots that pass `fits` and follow one another from the cell and the number of the ball to
the last state, `entryOk` states the rules for one ball. -/
private theorem entryOk_iff {i : Inst} {e : Entry}
    (h : e.2.1.map Prod.fst ++ [e.2.2] = (e.1, code i e.1 - 2) :: e.2.1.map next)
    (hf : ∀ s ∈ e.2.1, fits i s = true) :
    entryOk i e = true ↔ LegalShots i e.1 (dirs e.2.1) := by
  have hm (l : List (ℕ × ℕ)) (q : ℕ × ℕ) : cell q ∈ l.map cell ↔ q ∈ l :=
    List.mem_map_of_injective cell_injective
  by_cases hS : e.2.1 = []
  · simp [entryOk, LegalShots, hS, dirs]
  have hg (q : ℕ × ℕ) : InGrid i (cell q) ↔ q.1 < width i ∧ q.2 < i.length := by
    simp [InGrid, cell]
  rw [entryOk, decide_eq_true h, List.all_eq_true.2 hf, LegalShots, last_stop h hf hS,
    (run_eq h hf).1, (run_eq h hf).2, ← List.map_dropLast]
  simp only [List.forall_mem_map, hm, hg, Option.some_inj, cell_injective.eq_iff,
    exists_eq_right', dirs, List.length_map, Nat.one_le_iff_ne_zero, ne_eq,
    List.length_eq_zero_iff, hS, not_false_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, true_and,
    Bool.true_and, List.isEmpty_eq_false_iff, and_assoc]

/-! ### Soundness -/

/-- A board with a certificate that passes the check is well-formed and has a solution. -/
private theorem sound {i : Inst} {G : List Entry} (h : check i G = true) :
    WellFormed i ∧ HerugolfFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hh, hw⟩, hr⟩, hb⟩, hG⟩, hnd⟩, hq⟩ := h
  have hrun : ∀ e ∈ G, e.2.1.map Prod.fst ++ [e.2.2] = (e.1, code i e.1 - 2) :: e.2.1.map next ∧
      ∀ s ∈ e.2.1, fits i s = true := fun e he => by
    have := hG e he
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
    exact this.1
  -- the entries are on different cells, so a map gives each cell the directions of its entry
  have hinj : Function.Injective fun e : {e // e ∈ G} => e.1.1 := by
    have : (G.map Prod.fst).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      refine (List.nodup_flatMap.1 hnd).2.imp ?_
      exact fun {a b} hd (he : a.1 = b.1) =>
        List.disjoint_left.1 hd List.mem_cons_self (he ▸ List.mem_cons_self)
    exact fun a b hab => Subtype.ext (List.inj_on_of_nodup_map this a.2 b.2 hab)
  obtain ⟨plan, hplan⟩ : ∃ plan : ℕ × ℕ → List (Fin 4), ∀ e ∈ G, plan e.1 = dirs e.2.1 :=
    ⟨Function.extend _ (fun e : {e // e ∈ G} => dirs e.1.2.1) fun _ => [],
      fun e he => hinj.extend_apply _ _ ⟨e, he⟩⟩
  refine ⟨⟨hh, hw, hr⟩, plan, ?_, ?_, fun q hqh => ?_⟩
  · rw [← hb, List.forall_mem_map]
    exact fun e he => hplan e he ▸ (entryOk_iff (hrun e he).1 (hrun e he).2).1 (hG e he)
  · rw [← hb, List.flatMap_map]
    convert hnd.map cell_injective using 1
    rw [List.map_flatMap]
    refine List.flatMap_congr fun e he => ?_
    rw [hplan e he, (run_eq (hrun e he).1 (hrun e he).2).2, List.map_cons]
  · obtain ⟨e, he, rfl⟩ := hq q hqh
    refine ⟨e.1, hb ▸ List.mem_map_of_mem he, ?_⟩
    rw [hplan e he]
    refine last_stop (hrun e he).1 (hrun e he).2 fun hS => ?_
    have := hG e he
    simp [entryOk, hS] at this

/-! ### Completeness -/

/-- The state `x` is on the board, and its next shot is no longer than the height and width of the
board together. -/
private def Small (i : Inst) (x : State) : Prop :=
  x.1.1 < width i ∧ x.1.2 < i.length ∧ x.2 ≤ i.length + width i

/-- Let `p` be a cell on the board and `ds` shots from `p`, the next of length `ℓ`, that number at
most `ℓ` and cover only cells on the board; when `ds` is empty, let `ℓ` be at most the height and
width of the board together. Then there are certificate shots with the directions `ds` and a state
`e` such that the shots follow one another from the state `(p, ℓ)` to `e`, pass `fits`, have
directions below `4`, and all their states and `e` are `Small`. -/
private theorem exists_run {i : Inst} : ∀ {ds : List (Fin 4)} {p : ℕ × ℕ} {ℓ : ℕ},
    p.1 < width i → p.2 < i.length → (ds = [] → ℓ ≤ i.length + width i) → ds.length ≤ ℓ →
    (∀ q ∈ path (cell p) ℓ ds, InGrid i q) →
    ∃ (S : List Shot) (e : State), dirs S = ds ∧
      S.map Prod.fst ++ [e] = (p, ℓ) :: S.map next ∧ (∀ s ∈ S, fits i s = true ∧ s.2 < 4) ∧
      ∀ x ∈ S.map Prod.fst ++ [e], Small i x
  | [], p, ℓ, hx, hy, hℓ, _, _ => ⟨[], (p, ℓ), rfl, rfl, by simp, by simp [Small, *]⟩
  | d :: ds, p, ℓ, hx, hy, _, hle, hg => by
    rw [List.length_cons] at hle
    have hd : dirOf d.val = d := by fin_cases d <;> rfl
    have hstep : InGrid i (step (cell p) ℓ d) := hg _ <| by
      rw [path, shot_eq]
      exact List.mem_append_left _ (List.mem_map.2 ⟨ℓ - 1, by simp; omega, by
        rw [Nat.sub_add_cancel (by omega)]⟩)
    have hfit : ℓ ≤ i.length + width i ∧ (d.val = 1 → ℓ ≤ p.1) ∧ (3 ≤ d.val → ℓ ≤ p.2) := by
      simp only [InGrid, step, cell, dir] at hstep
      fin_cases d <;> simp at hstep ⊢ <;> omega
    have hm : cell (move p ℓ d.val) = step (cell p) ℓ d := by rw [cell_move hfit.2.1 hfit.2.2, hd]
    rw [← hm] at hstep
    simp only [InGrid, cell, Nat.cast_nonneg, Nat.cast_lt, true_and] at hstep
    obtain ⟨S, e, h₁, h₂, h₃, h₄⟩ := exists_run (ds := ds) hstep.1 hstep.2 (ℓ := ℓ - 1)
      (by omega) (by omega) fun q hq => hg q (by rw [path, ← hm]; exact List.mem_append_right _ hq)
    refine ⟨((p, ℓ), d.val) :: S, e, by rw [← h₁, dirs, List.map_cons, hd]; rfl, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.cons_append, h₂]; rfl
    · refine List.forall_mem_cons.2 ⟨⟨?_, d.isLt⟩, h₃⟩
      simp only [fits, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not]
      omega
    · exact List.forall_mem_cons.2 ⟨⟨hx, hy, hfit.1⟩, h₄⟩

/-- The cells in `cells` are on the board. -/
private theorem mem_cells {i : Inst} {q : ℕ × ℕ} (hq : q ∈ cells i) :
    q.1 < width i ∧ q.2 < i.length := by
  simp only [cells, List.mem_flatMap, List.mem_map, List.mem_range] at hq
  obtain ⟨y, hy, x, hx, rfl⟩ := hq
  exact ⟨hx, hy⟩

open BitstringEncoding Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolyTimeKit
open FrameLoop (polyDecodable_nat polyDecodable_prod polyDecodable_list)

/-- The encoding of a `Small` state has at most `8 * n + 3` bits when the height and the width
of the board are at most `n`. -/
private theorem length_state {i : Inst} {x : State} (h : Small i x) {n : ℕ}
    (hh : i.length ≤ n) (hw : width i ≤ n) : (bitEncode x).length ≤ 8 * n + 3 := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  have := size_le_self x.1.1
  have := size_le_self x.1.2
  have := size_le_self x.2
  omega

/-- For a well-formed board with a solution, there is a certificate that passes the check and has
at most `n ^ 2 * (256 * n ^ 2 + 200 * n + 15)` bits, where `n` is the length of the encoding of the
board. It lists the shots of each ball in the order of `balls`. -/
private theorem complete {i : Inst} (hw : WellFormed i) (h : HerugolfFeasible i) :
    ∃ G, check i G = true ∧ (bitEncode G).length ≤ (bitEncode i).length ^ 2 *
      (256 * (bitEncode i).length ^ 2 + 200 * (bitEncode i).length + 15) := by
  obtain ⟨plan, hl, hnd, hq⟩ := h
  have hrun : ∀ c ∈ balls i, ∃ (S : List Shot) (e : State), dirs S = plan c ∧
      S.map Prod.fst ++ [e] = (c, code i c - 2) :: S.map next ∧
      (∀ s ∈ S, fits i s = true ∧ s.2 < 4) ∧ ∀ x ∈ S.map Prod.fst ++ [e], Small i x := by
    intro c hc
    obtain ⟨h₁, h₂, h₃, -⟩ := hl c hc
    obtain ⟨hx, hy⟩ := mem_cells (List.mem_filter.1 hc).1
    exact exists_run hx hy (fun h => by simp [h] at h₁) h₂ h₃
  choose! S e hS hr hf hs using hrun
  refine ⟨(balls i).map fun c => (c, S c, e c), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
    refine ⟨⟨⟨⟨⟨⟨hw.1, hw.2.1⟩, hw.2.2⟩, ?_⟩, ?_⟩, ?_⟩, fun q hqh => ?_⟩
    · simp [Function.comp_def]
    · rw [List.forall_mem_map]
      exact fun c hc => (entryOk_iff (hr c hc) fun s hs => (hf c hc s hs).1).2 (hS c hc ▸ hl c hc)
    · refine .of_map cell ?_
      rw [List.flatMap_map, List.map_flatMap]
      convert hnd using 1
      refine List.flatMap_congr fun c hc => ?_
      rw [← hS c hc, (run_eq (hr c hc) fun s hs => (hf c hc s hs).1).2, List.map_cons]
    · obtain ⟨c, hc, hcq⟩ := hq q hqh
      refine ⟨_, List.mem_map_of_mem hc, cell_injective ?_⟩
      rw [← hS c hc, last_stop (hr c hc) fun s hs => (hf c hc s hs).1] at hcq
      · exact Option.some_inj.1 hcq
      · intro h
        have := (hl c hc).1
        simp [← hS c hc, h, dirs] at this
  · generalize hn : (bitEncode i).length = n
    have hh : i.length ≤ n := hn ▸ length_le_length_bitEncode i
    have hwd : width i ≤ n := by
      rcases i with _ | ⟨r, i⟩
      · simp [width]
      · have := length_le_length_bitEncode r
        have := length_bitEncode_le_of_mem (List.mem_cons_self (a := r) (l := i))
        simp only [width, List.headD_cons]
        omega
    have hb : (balls i).length ≤ n ^ 2 := by
      refine (List.length_filter_le _ _).trans ?_
      simpa [cells, List.length_flatMap, pow_two] using Nat.mul_le_mul hh hwd
    have he : ∀ x ∈ (balls i).map fun c => (c, S c, e c),
        (bitEncode x).length ≤ 128 * n ^ 2 + 100 * n + 7 := by
      rw [List.forall_mem_map]
      intro c hc
      have hx := fun x hx => length_state (hs c hc x hx) hh hwd
      have hc₀ : (c, code i c - 2) ∈ (S c).map Prod.fst ++ [e c] := hr c hc ▸ List.mem_cons_self
      have h₁ := hx _ hc₀
      have h₂ := hx (e c) (by simp)
      have hlen : (S c).length ≤ 2 * n := by
        have h₃ := (hl c hc).2.1
        rw [← hS c hc, dirs, List.length_map] at h₃
        have := (hs c hc _ hc₀).2.2
        dsimp only at this
        omega
      have h₃ := (length_bitEncode_list_le (l := S c) (m := 16 * n + 10) fun s hs' => by
        have h₄ := hx s.1 (List.mem_append_left _ (List.mem_map_of_mem hs'))
        have h₅ := (hf c hc s hs').2
        have h₆ := size_le_self s.2
        rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
        omega).trans (Nat.mul_le_mul_right _ hlen)
      simp only [length_bitEncode_prod] at h₁ h₂ ⊢
      nlinarith
    refine (length_bitEncode_list_le he).trans ?_
    rw [List.length_map]
    exact Nat.mul_le_mul hb (by omega)

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le

/-- The check is raw polynomial-time. -/
private theorem polyCheck : PolyRaw fun z : Inst × List Entry => check z.1 z.2 := by
  unfold check entryOk cover fits next move holes balls water cells code width
  simp only [List.dropLast_eq_take, ← List.dedup_eq_self]
  fun_prop

/-- **HERUGOLF belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem herugolf_mem_NP :
    herugolfDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  have hs := polyCanonical_prod (polyCanonical_prod hn hn) hn
  have ds := polyDecodable_prod (polyDecodable_prod dn dn) dn
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ HerugolfFeasible i)
    (polyCanonical_list (polyCanonical_list hn)) (polyDecodable_list (polyDecodable_list dn))
    (polyCanonical_list (polyCanonical_prod (polyCanonical_prod hn hn)
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hs hn)) hs)))
    (polyDecodable_list (polyDecodable_prod (polyDecodable_prod dn dn)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod ds dn)) ds)))
    (fun x => ?_) polyCheck (fun _ _ => sound)
    (Polynomial.X ^ 2 * (256 * Polynomial.X ^ 2 + 200 * Polynomial.X + 15)) fun i h => ?_
  · cases hx : bitDecode (α := HerugolfInstance) x <;> simp [herugolfDec, hx]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.Herugolf
