/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HerugolfDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# HERUGOLF belongs to NP

This module proves `herugolf_mem_NP`: HERUGOLF belongs to NP.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.Herugolf

private abbrev Inst := HerugolfInstance

/-- A shot of a certificate, a pair of pairs: the cell where it stops, then its number `t` among
the shots of its ball (from `0`) and its direction (`0` to `3`, as in `dir`). -/
private abbrev Shot := Prod (ℕ × ℕ) (Prod ℕ ℕ)

/-- A certificate entry: a cell of the board and the shots of the ball on it (none for any other
cell). -/
private abbrev Entry := (ℕ × ℕ) × List Shot

/-- The shot before the first shot of the ball on `p`: it stops on `p`, and direction `5` marks
it. -/
private def before (p : ℕ × ℕ) : Shot := (p, 0, 5)

/-- The shot after the last shot of a ball; direction `4` marks it. -/
private def after : Shot := ((0, 0), 0, 4)

/-- The entry after the last entry; its first shot is `after`. -/
private def afterEntry : Entry := ((0, 0), [after])

/-- A direction of a certificate shot as a direction of `dir`. -/
private def dirOf (d : ℕ) : Fin 4 := ⟨d % 4, Nat.mod_lt _ (by decide)⟩

/-- The cell `q` is on the board. -/
private def onBoard (i : Inst) (q : ℕ × ℕ) : Bool :=
  decide (q.1 < width i) && decide (q.2 < i.length)

/-- The shot numbered `t` of a ball with code `c` (number `c - 2`), in direction `d`, has
positive length `c - 2 - t` and goes from `a` to `b`. -/
private def lands (c t d : ℕ) (a b : ℕ × ℕ) : Bool :=
  decide (t + 2 < c) &&
    ((decide (d = 0) && decide (a.1 + c = b.1 + (t + 2)) && decide (a.2 = b.2)) ||
      (decide (d = 1) && decide (b.1 + c = a.1 + (t + 2)) && decide (a.2 = b.2)) ||
      (decide (d = 2) && decide (a.2 + c = b.2 + (t + 2)) && decide (a.1 = b.1)) ||
      (decide (d = 3) && decide (b.2 + c = a.2 + (t + 2)) && decide (a.1 = b.1)))

/-- The shot `s` after `r` (`before p` for the first shot) of a ball with code `c`: it is numbered
after `r`, goes from `r`'s stop to a cell on the board that is not water, and `r`'s stop, when `r`
is a shot, is not a hole. -/
private def follows (i : Inst) (c : ℕ) (r s : Shot) : Bool :=
  decide (s.2.1 = if r.2.2 = 5 then 0 else r.2.1 + 1) && lands c s.2.1 s.2.2 r.1 s.1 &&
    onBoard i s.1 && !decide (code i s.1 = 2) && (decide (r.2.2 = 5) || !decide (code i r.1 = 1))

/-- Consecutive shots `r` and `s` (`s = after` when `r` is the last) of a ball with code `c`:
`r` has no direction `4`; when `r` is the last, it is a shot that stops on a hole. -/
private def flies (i : Inst) (c : ℕ) (r s : Shot) : Bool :=
  !decide (r.2.2 = 4) &&
    if s.2.2 = 4 then !decide (r.2.2 = 5) && decide (code i r.1 = 1) else follows i c r s

/-- `P` on every pair of consecutive shots after `r`, the last followed by `after`. -/
private def chain (P : Shot → Shot → Bool) : Shot → List Shot → Bool
  | r, [] => P r after
  | r, s :: ss => P r s && chain P s ss

/-- The entry after `e` in row-major order (`afterEntry` after the last): `e` is on the board, and
`n` is on the next cell, or `e` is on the last cell. -/
private def nextOk (i : Inst) (e n : Entry) : Bool :=
  onBoard i e.1 &&
    if n.2.head?.map (·.2.2) = some 4 then
      !decide (e.1.1 + 1 < width i) && !decide (e.1.2 + 1 < i.length)
    else if e.1.1 + 1 < width i then decide (n.1.1 = e.1.1 + 1) && decide (n.1.2 = e.1.2)
    else decide (n.1.1 = 0) && decide (n.1.2 = e.1.2 + 1)

/-- `nextOk` on every pair of consecutive entries from `e`, the last followed by `afterEntry`. -/
private def grid (i : Inst) : Entry → List Entry → Bool
  | e, [] => nextOk i e afterEntry
  | e, n :: ns => nextOk i e n && grid i n ns

/-- The entry of a ball has its shots; any other entry has none. -/
private def entryOk (i : Inst) (e : Entry) : Bool :=
  if 3 ≤ code i e.1 then chain (flies i (code i e.1)) (before e.1) e.2 else e.2.isEmpty

/-- The corner of the cells a shot from `a` to `b` in direction `d` covers, with the least
coordinates. -/
private def lo (d : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ :=
  if d = 0 then (a.1 + 1, a.2) else if d = 1 then (b.1, a.2) else if d = 2 then (a.1, a.2 + 1)
  else (a.1, b.2)

/-- The corner opposite to `lo`, outside the covered cells: they are the cells `q` with
`lo ≤ q < hi` in both coordinates. -/
private def hi (d : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ :=
  if d = 0 then (b.1 + 1, a.2 + 1) else if d = 1 then (a.1, a.2 + 1)
  else if d = 2 then (a.1 + 1, b.2 + 1) else (a.1 + 1, a.2)

/-- `q` lies in the box from `l` to `h`. -/
private def inBox (q l h : ℕ × ℕ) : Bool :=
  decide (l.1 ≤ q.1) && decide (q.1 < h.1) && decide (l.2 ≤ q.2) && decide (q.2 < h.2)

/-- The boxes from `l` to `h` and from `l'` to `h'` share a cell. -/
private def meets (l h l' h' : ℕ × ℕ) : Bool :=
  decide (l.1 < h'.1) && decide (l'.1 < h.1) && decide (l.2 < h'.2) && decide (l'.2 < h.2)

/-- The shot `s` after `r` does not cover the cell `q` of a ball or a hole, unless `q` is a hole
where `s` stops. -/
private def clear (i : Inst) (q : ℕ × ℕ) (r s : Shot) : Bool :=
  decide (s.2.2 = 4) || !inBox q (lo s.2.2 r.1 s.1) (hi s.2.2 r.1 s.1) ||
    (decide (code i q = 1) && decide (s.1 = q))

/-- The shot `s` after `r` of the ball on `p` and the shot `s'` after `r'` of the ball on `p'` are
the same shot or cover no common cell. -/
private def apart (p : ℕ × ℕ) (r s : Shot) (p' : ℕ × ℕ) (r' s' : Shot) : Bool :=
  decide (s.2.2 = 4) || decide (s'.2.2 = 4) || (decide (p = p') && decide (s.2.1 = s'.2.1)) ||
    !meets (lo s.2.2 r.1 s.1) (hi s.2.2 r.1 s.1) (lo s'.2.2 r'.1 s'.1) (hi s'.2.2 r'.1 s'.1)

/-- The certificate starts on the cell `(0, 0)`, and its entries pass `grid`. -/
private def gridOk (i : Inst) : List Entry → Bool
  | [] => false
  | e :: es => decide (e.1 = (0, 0)) && grid i e es

/-- The verifier's test on a decoded board and a decoded certificate. -/
private def test (i : Inst) (G : List Entry) : Bool :=
  decide (0 < i.length) && decide (0 < width i) && i.all (fun r => decide (r.length = width i)) &&
    gridOk i G &&
    G.all (entryOk i) &&
    (G.all fun e => (!decide (code i e.1 = 1) && !decide (3 ≤ code i e.1)) ||
      G.all fun f => chain (clear i e.1) (before f.1) f.2) &&
    (G.all fun e => chain (fun r s => G.all fun f => chain (apart e.1 r s f.1) (before f.1) f.2)
      (before e.1) e.2) &&
    G.all fun e => !decide (code i e.1 = 1) || G.any fun f => f.2.any fun s => decide (s.1 = e.1)

/-! ### Shots of the certificate against shots of the board -/

private theorem lands_step {c t d : ℕ} {a b : ℕ × ℕ} (h : lands c t d a b = true) :
    d < 4 ∧ t + 2 < c ∧ step (cell a) (c - 2 - t) (dirOf d) = cell b := by
  simp only [lands, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨ht, h⟩ := h
  refine ⟨by omega, ht, ?_⟩
  rcases h with ((⟨⟨rfl, h1⟩, h2⟩ | ⟨⟨rfl, h1⟩, h2⟩) | ⟨⟨rfl, h1⟩, h2⟩) | ⟨⟨rfl, h1⟩, h2⟩ <;>
    simp only [step, cell, dirOf, dir] <;> ext <;> simp <;> omega

/-- The cells a shot covers are the cells of its box. -/
private theorem mem_shot {c t d : ℕ} {a b : ℕ × ℕ} (h : lands c t d a b = true) (q : ℤ × ℤ) :
    q ∈ shot (cell a) (c - 2 - t) (dirOf d) ↔
      ∃ q' : ℕ × ℕ, q = cell q' ∧ inBox q' (lo d a b) (hi d a b) = true := by
  simp only [lands, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨ht, h⟩ := h
  rcases h with ((⟨⟨rfl, h1⟩, h2⟩ | ⟨⟨rfl, h1⟩, h2⟩) | ⟨⟨rfl, h1⟩, h2⟩) | ⟨⟨rfl, h1⟩, h2⟩ <;>
    simp only [shot, cell, dir, Int.reduceNeg, dirOf, Nat.zero_mod, Nat.one_mod, Nat.reduceMod,
      Nat.mod_succ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Prod.smul_mk, Int.zsmul_eq_mul, mul_neg, mul_one,
      neg_add_rev, mul_zero, Prod.mk_add_mk, add_zero, List.pure_def, List.bind_eq_flatMap,
      List.mem_map, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
      ↓existsAndEq, and_true, inBox, lo, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      Nat.succ_ne_self, ↓reduceIte, Order.add_one_le_iff, hi, Order.lt_add_one_iff,
      Bool.and_eq_true, decide_eq_true_eq, Prod.exists] <;> constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨a.1 + u + 1, a.2, by simp; omega, by omega⟩
  · rintro ⟨x, y, rfl, h⟩
    exact ⟨x - a.1 - 1, by omega, by simp; omega⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨a.1 - u - 1, a.2, by simp; omega, by omega⟩
  · rintro ⟨x, y, rfl, h⟩
    exact ⟨a.1 - x - 1, by omega, by simp; omega⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨a.1, a.2 + u + 1, by simp; omega, by omega⟩
  · rintro ⟨x, y, rfl, h⟩
    exact ⟨y - a.2 - 1, by omega, by simp; omega⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨a.1, a.2 - u - 1, by simp; omega, by omega⟩
  · rintro ⟨x, y, rfl, h⟩
    exact ⟨a.2 - y - 1, by omega, by simp; omega⟩

/-- Boxes sharing a cell meet. -/
private theorem meets_of_mem {q l h l' h' : ℕ × ℕ} (h₁ : inBox q l h = true)
    (h₂ : inBox q l' h' = true) : meets l h l' h' = true := by
  simp only [meets, inBox, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂ ⊢
  obtain ⟨⟨⟨a₁, a₂⟩, a₃⟩, a₄⟩ := h₁
  obtain ⟨⟨⟨b₁, b₂⟩, b₃⟩, b₄⟩ := h₂
  exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩

/-- Nonempty boxes that meet share a cell. -/
private theorem mem_of_meets {l h l' h' : ℕ × ℕ} (hl : l.1 < h.1 ∧ l.2 < h.2)
    (hl' : l'.1 < h'.1 ∧ l'.2 < h'.2) (hm : meets l h l' h' = true) :
    ∃ q, inBox q l h = true ∧ inBox q l' h' = true := by
  simp only [meets, inBox, Bool.and_eq_true, decide_eq_true_eq] at *
  refine ⟨(max l.1 l'.1, max l.2 l'.2), ?_, ?_⟩ <;> simp only [Nat.max_def] <;> split_ifs <;>
    omega

/-- The number of the first shot after `r`. -/
private def nextNo (r : Shot) : ℕ := if r.2.2 = 5 then 0 else r.2.1 + 1

/-- The directions of the shots. -/
private def dirs (ss : List Shot) : List (Fin 4) := ss.map fun s => dirOf s.2.2

/-- The parts of `follows`. -/
private theorem follows_parts {i : Inst} {c : ℕ} {r s : Shot} (h : follows i c r s = true) :
    s.2.1 = nextNo r ∧ lands c s.2.1 s.2.2 r.1 s.1 = true ∧ onBoard i s.1 = true ∧
      code i s.1 ≠ 2 ∧ (r.2.2 = 5 ∨ code i r.1 ≠ 1) := by
  simp only [follows, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- In an accepted chain, each shot after `r` follows the one before it. -/
private theorem follows_of_chain {i : Inst} {c : ℕ} {r s : Shot} {ss : List Shot}
    (h : chain (flies i c) r (s :: ss) = true) :
    follows i c r s = true ∧ chain (flies i c) s ss = true := by
  simp only [chain, Bool.and_eq_true] at h
  obtain ⟨h₁, h₂⟩ := h
  have hs : s.2.2 ≠ 4 := by
    cases ss <;> simp_all [chain, flies]
  simp only [flies, hs, ite_false, Bool.and_eq_true] at h₁
  exact ⟨h₁.2, h₂⟩

/-- The shot after `r` is not numbered beyond the shots a ball with code `c` has. -/
private theorem nextNo_le {i : Inst} {c : ℕ} {r s : Shot} (h : follows i c r s = true) :
    nextNo s + 2 ≤ c := by
  obtain ⟨ht, hl, -⟩ := follows_parts h
  obtain ⟨hd, hlt, -⟩ := lands_step hl
  have : s.2.2 ≠ 5 := by omega
  simp only [nextNo, this, ite_false]
  omega

private theorem stops_eq {i : Inst} {c : ℕ} :
    ∀ (r : Shot) (ss : List Shot), chain (flies i c) r ss = true →
      stops (cell r.1) (c - 2 - nextNo r) (dirs ss) = ss.map fun s => cell s.1
  | _, [] => fun _ => rfl
  | r, s :: ss => fun h => by
    obtain ⟨hf, hc⟩ := follows_of_chain h
    obtain ⟨ht, hl, -⟩ := follows_parts hf
    obtain ⟨hd, hlt, hstep⟩ := lands_step hl
    have h5 : s.2.2 ≠ 5 := by omega
    have hn : c - 2 - s.2.1 - 1 = c - 2 - nextNo s := by
      simp only [nextNo, h5, ite_false]
      omega
    rw [dirs, List.map_cons, stops, ← ht, hstep, hn, ← dirs, stops_eq s ss hc, List.map_cons]

/-- In an accepted chain, every shot follows the one before it. -/
private theorem follows_of_mem {i : Inst} {c : ℕ} :
    ∀ {r : Shot} {ss : List Shot}, chain (flies i c) r ss = true →
      ∀ p ∈ (r :: ss).zip ss, follows i c p.1 p.2 = true
  | _, [], _ => by simp
  | r, s :: ss, h => by
    obtain ⟨hf, hc⟩ := follows_of_chain h
    intro p hp
    rw [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hf
    · exact follows_of_mem hc p hp

private theorem path_eq {i : Inst} {c : ℕ} :
    ∀ (r : Shot) (ss : List Shot), chain (flies i c) r ss = true →
      path (cell r.1) (c - 2 - nextNo r) (dirs ss) =
        ((r :: ss).zip ss).flatMap fun p => shot (cell p.1.1) (c - 2 - p.2.2.1) (dirOf p.2.2.2)
  | _, [] => fun _ => rfl
  | r, s :: ss => fun h => by
    obtain ⟨hf, hc⟩ := follows_of_chain h
    obtain ⟨ht, hl, -⟩ := follows_parts hf
    obtain ⟨hd, hlt, hstep⟩ := lands_step hl
    have h5 : s.2.2 ≠ 5 := by omega
    have hn : c - 2 - s.2.1 - 1 = c - 2 - nextNo s := by
      simp only [nextNo, h5, ite_false]
      omega
    rw [dirs, List.map_cons, path, ← ht, hstep, hn, ← dirs, path_eq s ss hc, List.zip_cons_cons,
      List.flatMap_cons]

/-- The cells a ball's shots cover are the cells of their boxes. -/
private theorem mem_path {i : Inst} {c : ℕ} {r : Shot} {ss : List Shot}
    (h : chain (flies i c) r ss = true) (q : ℤ × ℤ) :
    q ∈ path (cell r.1) (c - 2 - nextNo r) (dirs ss) ↔
      ∃ p ∈ (r :: ss).zip ss, ∃ q' : ℕ × ℕ, q = cell q' ∧
        inBox q' (lo p.2.2.2 p.1.1 p.2.1) (hi p.2.2.2 p.1.1 p.2.1) = true := by
  rw [path_eq r ss h, List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hq⟩
    exact ⟨p, hp, (mem_shot (follows_parts (follows_of_mem h p hp)).2.1 q).1 hq⟩
  · rintro ⟨p, hp, hq⟩
    exact ⟨p, hp, (mem_shot (follows_parts (follows_of_mem h p hp)).2.1 q).2 hq⟩

/-! ### The entries are the cells of the board -/

/-- The cell numbered `k` in row-major order on a board of width `w`. -/
private def idx (w k : ℕ) : ℕ × ℕ := (k % w, k / w)

private theorem cells_eq (i : Inst) :
    cells i = (List.range (i.length * width i)).map (idx (width i)) := by
  rw [cells]
  generalize i.length = h
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append,
      List.map_map, List.flatMap_singleton]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    have hx := List.mem_range.mp hx
    have hw : 0 < width i := by omega
    simp only [Function.comp_apply, idx, Prod.mk.injEq]
    exact ⟨by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx],
      by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hx, Nat.zero_add]⟩

private theorem idx_succ_of_lt {w k : ℕ} (h : (idx w k).1 + 1 < w) :
    idx w (k + 1) = ((idx w k).1 + 1, (idx w k).2) := by
  simp only [idx] at *
  have hw : 0 < w := by omega
  have hk := Nat.mod_add_div k w
  have e : (k + 1) / w = k / w ∧ (k + 1) % w = k % w + 1 :=
    (Nat.div_mod_unique hw).2 ⟨by omega, h⟩
  exact Prod.ext e.2 e.1

private theorem idx_succ_of_eq {w k : ℕ} (h : (idx w k).1 + 1 = w) :
    idx w (k + 1) = (0, (idx w k).2 + 1) := by
  simp only [idx] at *
  have hw : 0 < w := by omega
  have hk := Nat.mod_add_div k w
  have e : (k + 1) / w = k / w + 1 ∧ (k + 1) % w = 0 :=
    (Nat.div_mod_unique hw).2 ⟨by rw [Nat.mul_add, Nat.mul_one]; omega, hw⟩
  exact Prod.ext e.2 e.1

/-- Entries passing `grid` from the cell numbered `k` are on the cells numbered from `k` to the
last cell of the board, when none of them looks like `afterEntry`. -/
private theorem grid_cells {i : Inst} :
    ∀ (k : ℕ) (e : Entry) (es : List Entry), e.1 = idx (width i) k →
      (∀ n ∈ es, n.2.head?.map (·.2.2) ≠ some 4) → grid i e es = true →
      (e :: es).map Prod.fst = (List.range' k (es.length + 1)).map (idx (width i)) ∧
        k + es.length + 1 = i.length * width i
  | k, e, [], he, _, hg => by
    simp only [grid, nextOk, afterEntry, List.head?_cons, Option.map_some, after, reduceIte,
      onBoard, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      not_lt] at hg
    rw [he] at hg
    simp only [idx] at hg
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hg
    have hk := Nat.mod_add_div k (width i)
    have hl : i.length = k / width i + 1 := by omega
    refine ⟨by simp [he], ?_⟩
    rw [hl, Nat.add_mul, Nat.one_mul, Nat.mul_comm, List.length_nil]
    omega
  | k, e, n :: ns, he, hr, hg => by
    simp only [grid, Bool.and_eq_true] at hg
    obtain ⟨hn, hg⟩ := hg
    have hn4 := hr n List.mem_cons_self
    simp only [nextOk, hn4, ite_false, onBoard, Bool.and_eq_true, decide_eq_true_eq] at hn
    obtain ⟨⟨h₁, h₂⟩, hn⟩ := hn
    rw [he] at h₁ h₂ hn
    have hn' : n.1 = idx (width i) (k + 1) := by
      by_cases hx : (idx (width i) k).1 + 1 < width i
      · simp only [hx, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hn
        rw [idx_succ_of_lt hx]
        exact Prod.ext hn.1 hn.2
      · simp only [hx, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hn
        rw [idx_succ_of_eq (by omega)]
        exact Prod.ext hn.1 hn.2
    obtain ⟨ih₁, ih₂⟩ :=
      grid_cells (k + 1) n ns hn' (fun m hm => hr m (List.mem_cons_of_mem _ hm)) hg
    refine ⟨?_, by simp only [List.length_cons] at ih₂ ⊢; omega⟩
    rw [List.map_cons, ih₁, he, List.length_cons]
    simp [List.range'_succ]

/-! ### Consecutive shots -/

private theorem chain_iff (P : Shot → Shot → Bool) :
    ∀ (r : Shot) (ss : List Shot),
      chain P r ss = true ↔ ∀ p ∈ (r :: ss).zip (ss ++ [after]), P p.1 p.2 = true
  | r, [] => by simp [chain]
  | r, s :: ss => by
    rw [chain, Bool.and_eq_true, chain_iff P s ss]
    simp

private theorem mem_zip_after {r : Shot} {ss : List Shot} {p : Shot × Shot}
    (h : p ∈ (r :: ss).zip ss) : p ∈ (r :: ss).zip (ss ++ [after]) := by
  induction ss generalizing r with
  | nil => simp at h
  | cons s ss ih =>
    rw [List.zip_cons_cons, List.mem_cons] at h
    rw [List.cons_append, List.zip_cons_cons, List.mem_cons]
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (ih h)

/-- The shots after `r` are numbered from `nextNo r` on, in order. -/
private theorem numbered {i : Inst} {c : ℕ} :
    ∀ {r : Shot} {ss : List Shot}, chain (flies i c) r ss = true →
      ∀ s ∈ ss, nextNo r ≤ s.2.1 ∧ s.2.2 < 4
  | _, [], _ => by simp
  | r, s :: ss, h => by
    obtain ⟨hf, hc⟩ := follows_of_chain h
    obtain ⟨ht, hl, -⟩ := follows_parts hf
    obtain ⟨hd, -⟩ := lands_step hl
    intro s' hs'
    rcases List.mem_cons.mp hs' with rfl | hs'
    · exact ⟨ht.ge, hd⟩
    · have := numbered hc s' hs'
      have h5 : s.2.2 ≠ 5 := by omega
      simp only [nextNo, h5, ite_false] at this
      exact ⟨by omega, this.2⟩

/-- A ball with code `c` has at most `c - 2 - nextNo r` shots after `r`. -/
private theorem length_le {i : Inst} {c : ℕ} :
    ∀ {r : Shot} {ss : List Shot}, chain (flies i c) r ss = true → nextNo r + 2 ≤ c →
      ss.length + nextNo r + 2 ≤ c
  | _, [], _, h => by simpa using h
  | r, s :: ss, h, _ => by
    obtain ⟨hf, hc⟩ := follows_of_chain h
    obtain ⟨ht, -⟩ := follows_parts hf
    have hs := nextNo_le hf
    have := length_le hc hs
    have hd := (numbered h s List.mem_cons_self).2
    have h5 : s.2.2 ≠ 5 := by omega
    simp only [nextNo, h5, ite_false] at this hs
    simp only [List.length_cons]
    omega

/-- The last shot stops on a hole, and the stop of any other shot is not a hole. -/
private theorem last_hole {i : Inst} {c : ℕ} :
    ∀ {r : Shot} {ss : List Shot}, chain (flies i c) r ss = true →
      (∀ h : ss ≠ [], code i (ss.getLast h).1 = 1) ∧
        ∀ p ∈ (r :: ss).zip ss, p.1.2.2 = 5 ∨ code i p.1.1 ≠ 1
  | r, [], h => by simp
  | r, s :: ss, h => by
    obtain ⟨hf, hc⟩ := follows_of_chain h
    obtain ⟨ih₁, ih₂⟩ := last_hole hc
    refine ⟨fun _ => ?_, fun p hp => ?_⟩
    · cases ss with
      | nil =>
        simp only [chain, flies, after, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, reduceIte, decide_eq_true_eq] at hc
        exact hc.2.2
      | cons s' ss => simpa using ih₁ (List.cons_ne_nil _ _)
    · rw [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact (follows_parts hf).2.2.2.2
      · exact ih₂ p hp

/-- The cells of a shot between cells on the board are on the board. -/
private theorem onBoard_of_inBox {i : Inst} {c t d : ℕ} {a b q : ℕ × ℕ}
    (hl : lands c t d a b = true) (ha : onBoard i a = true) (hb : onBoard i b = true)
    (hq : inBox q (lo d a b) (hi d a b) = true) : onBoard i q = true := by
  obtain ⟨hd, -⟩ := lands_step hl
  simp only [lands, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
  simp only [onBoard, Bool.and_eq_true, decide_eq_true_eq] at ha hb ⊢
  simp only [inBox, Bool.and_eq_true, decide_eq_true_eq] at hq
  rcases hl.2 with ((⟨⟨rfl, -⟩, -⟩ | ⟨⟨rfl, -⟩, -⟩) | ⟨⟨rfl, -⟩, -⟩) | ⟨⟨rfl, -⟩, -⟩ <;>
    simp only [lo, hi, reduceIte, Nat.reduceEqDiff] at hq <;> omega

/-- The boxes of shots are nonempty. -/
private theorem box_nonempty {c t d : ℕ} {a b : ℕ × ℕ} (hl : lands c t d a b = true) :
    (lo d a b).1 < (hi d a b).1 ∧ (lo d a b).2 < (hi d a b).2 := by
  simp only [lands, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
  rcases hl.2 with ((⟨⟨rfl, -⟩, -⟩ | ⟨⟨rfl, -⟩, -⟩) | ⟨⟨rfl, -⟩, -⟩) | ⟨⟨rfl, -⟩, -⟩ <;>
    simp only [lo, hi, reduceIte, Nat.reduceEqDiff] <;> omega

/-! ### Distinct cells -/

private theorem shot_nodup (p : ℤ × ℤ) (ℓ : ℕ) (d : Fin 4) : (shot p ℓ d).Nodup := by
  simp only [shot, List.bind_eq_flatMap, List.pure_def]
  rw [show List.flatMap (fun a : ℕ => [(a : ℤ)]) (List.range ℓ) = (List.range ℓ).map Nat.cast from
    List.flatMap_pure_eq_map _ _]
  refine List.Nodup.map (fun t t' h => ?_) (List.Nodup.map Nat.cast_injective List.nodup_range)
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  match d with
  | ⟨0, _⟩ => simp [dir] at h₁; omega
  | ⟨1, _⟩ => simp [dir] at h₁; omega
  | ⟨2, _⟩ => simp [dir] at h₂; omega
  | ⟨3, _⟩ => simp [dir] at h₂; omega

/-- Consecutive shots are numbered in increasing order. -/
private theorem zip_pairwise {i : Inst} {c : ℕ} :
    ∀ {r : Shot} {ss : List Shot}, chain (flies i c) r ss = true →
      ((r :: ss).zip ss).Pairwise fun p p' => p.2.2.1 < p'.2.2.1
  | _, [], _ => by simp
  | r, s :: ss, h => by
    obtain ⟨hf, hc⟩ := follows_of_chain h
    rw [List.zip_cons_cons, List.pairwise_cons]
    refine ⟨fun p hp => ?_, zip_pairwise hc⟩
    have hp2 : p.2 ∈ ss := (List.of_mem_zip hp).2
    have := (numbered hc p.2 hp2).1
    have hd := (numbered h s List.mem_cons_self).2
    have h5 : s.2.2 ≠ 5 := by omega
    simp only [nextNo, h5, ite_false] at this
    change s.2.1 < p.2.2.1
    omega

/-- A ball's shots cover distinct cells when the boxes of shots with different numbers do not
meet. -/
private theorem path_nodup {i : Inst} {c : ℕ} {r : Shot} {ss : List Shot}
    (h : chain (flies i c) r ss = true)
    (hd : ∀ p ∈ (r :: ss).zip ss, ∀ p' ∈ (r :: ss).zip ss, p.2.2.1 ≠ p'.2.2.1 →
      meets (lo p.2.2.2 p.1.1 p.2.1) (hi p.2.2.2 p.1.1 p.2.1)
        (lo p'.2.2.2 p'.1.1 p'.2.1) (hi p'.2.2.2 p'.1.1 p'.2.1) = false) :
    (path (cell r.1) (c - 2 - nextNo r) (dirs ss)).Nodup := by
  have cell_inj : Function.Injective cell :=
    Prod.map_injective.2 ⟨Nat.cast_injective, Nat.cast_injective⟩
  rw [path_eq r ss h, List.nodup_flatMap]
  refine ⟨fun p _ => shot_nodup _ _ _, (zip_pairwise h).imp_of_mem fun hp hp' hlt => ?_⟩
  simp only [Function.onFun]
  rw [List.disjoint_left]
  intro q hq hq'
  obtain ⟨q₁, rfl, h₁⟩ := (mem_shot (follows_parts (follows_of_mem h _ hp)).2.1 q).1 hq
  obtain ⟨q₂, hq₂, h₂⟩ := (mem_shot (follows_parts (follows_of_mem h _ hp')).2.1 _).1 hq'
  obtain rfl := cell_inj hq₂
  have := hd _ hp _ hp' (by omega)
  rw [meets_of_mem h₁ h₂] at this
  exact Bool.noConfusion this

/-! ### The rules of one ball -/

private theorem mem_cells {i : Inst} {q : ℕ × ℕ} : q ∈ cells i ↔ onBoard i q = true := by
  simp only [cells, List.mem_flatMap, List.mem_range, List.mem_map, onBoard, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, x, hx, rfl⟩
    exact ⟨hx, hy⟩
  · intro h
    exact ⟨q.2, h.2, q.1, h.1, rfl⟩


private theorem stops_onBoard {i : Inst} {c : ℕ} :
    ∀ {r : Shot} {ss : List Shot}, chain (flies i c) r ss = true →
      ∀ s ∈ ss, onBoard i s.1 = true ∧ code i s.1 ≠ 2
  | _, [], _ => by simp
  | r, s :: ss, h => by
    obtain ⟨hf, hc⟩ := follows_of_chain h
    intro s' hs'
    rcases List.mem_cons.mp hs' with rfl | hs'
    · exact ⟨(follows_parts hf).2.2.1, (follows_parts hf).2.2.2.1⟩
    · exact stops_onBoard hc s' hs'

/-- A ball has a shot. -/
private theorem shots_ne_nil {i : Inst} {c : ℕ} {p : ℕ × ℕ} {ss : List Shot}
    (h : chain (flies i c) (before p) ss = true) : ss ≠ [] := by
  rintro rfl
  simp [chain, flies, before, after] at h

/-- The cells a ball on `p` covers are on the board. -/
private theorem path_onBoard {i : Inst} {c : ℕ} {p : ℕ × ℕ} {ss : List Shot}
    (h : chain (flies i c) (before p) ss = true) (hp : onBoard i p = true) {q : ℤ × ℤ}
    (hq : q ∈ path (cell p) (c - 2) (dirs ss)) :
    ∃ q' : ℕ × ℕ, q = cell q' ∧ onBoard i q' = true := by
  obtain ⟨pr, hpr, q', rfl, hq'⟩ := (mem_path h q).1 hq
  refine ⟨q', rfl, onBoard_of_inBox (follows_parts (follows_of_mem h pr hpr)).2.1 ?_
    (stops_onBoard h _ (List.of_mem_zip hpr).2).1 hq'⟩
  rcases List.mem_cons.mp (List.of_mem_zip hpr).1 with h₁ | h₁
  · rw [h₁]
    exact hp
  · exact (stops_onBoard h _ h₁).1

/-- The last cell a ball covers is the stop of its last shot. -/
private theorem path_getLast? {i : Inst} {c : ℕ} :
    ∀ {r : Shot} {ss : List Shot}, chain (flies i c) r ss = true → (hne : ss ≠ []) →
      (path (cell r.1) (c - 2 - nextNo r) (dirs ss)).getLast? = some (cell (ss.getLast hne).1)
  | r, s :: ss, h, _ => by
    obtain ⟨hf, hc⟩ := follows_of_chain h
    obtain ⟨ht, hl, -⟩ := follows_parts hf
    obtain ⟨hd, hlt, hstep⟩ := lands_step hl
    have h5 : s.2.2 ≠ 5 := by omega
    have hn : c - 2 - s.2.1 - 1 = c - 2 - nextNo s := by
      simp only [nextNo, h5, ite_false]
      omega
    rw [dirs, List.map_cons, path, ← ht, hstep, hn, ← dirs]
    cases ss with
    | nil =>
      simp only [dirs, List.map_nil, path, List.append_nil, List.getLast_singleton]
      rw [← hstep]
      -- a shot of positive length ends on its last cell
      obtain ⟨m, hm⟩ : ∃ m, c - 2 - s.2.1 = m + 1 := ⟨c - 2 - s.2.1 - 1, by omega⟩
      rw [hm]
      simp [shot, step, List.range_succ]
    | cons s' ss =>
      rw [List.getLast?_append_of_ne_nil _ ?_, path_getLast? hc (List.cons_ne_nil _ _),
        List.getLast_cons_cons]
      intro he
      have := path_getLast? hc (List.cons_ne_nil s' ss)
      rw [he] at this
      simp at this

private theorem last_or_next {r s : Shot} {ss : List Shot} (hs : s ∈ ss) :
    (∃ hne : ss ≠ [], s = ss.getLast hne) ∨ ∃ s', (s, s') ∈ (r :: ss).zip ss := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
  by_cases hk' : k + 1 < ss.length
  · right
    refine ⟨ss[k + 1], ?_⟩
    have hz : k + 1 < ((r :: ss).zip ss).length := by simp; omega
    have := List.getElem_mem hz
    rw [List.getElem_zip] at this
    simpa using this
  · left
    refine ⟨List.ne_nil_of_mem hs, ?_⟩
    rw [List.getLast_eq_getElem]
    congr 1
    omega

private theorem mem_holes {i : Inst} {q : ℕ × ℕ} :
    q ∈ holes i ↔ onBoard i q = true ∧ code i q = 1 :=
  List.mem_filter.trans (and_congr mem_cells decide_eq_true_iff)

private theorem mem_balls {i : Inst} {q : ℕ × ℕ} :
    q ∈ balls i ↔ onBoard i q = true ∧ 3 ≤ code i q :=
  List.mem_filter.trans (and_congr mem_cells decide_eq_true_iff)

private theorem mem_water {i : Inst} {q : ℕ × ℕ} :
    q ∈ water i ↔ onBoard i q = true ∧ code i q = 2 :=
  List.mem_filter.trans (and_congr mem_cells decide_eq_true_iff)

/-- A ball's certificate shots, when its covered cells are distinct and no shot passes over a
ball or a hole, follow the rules. -/
private theorem legal {i : Inst} {c : ℕ × ℕ} {ss : List Shot} (hc : onBoard i c = true)
    (h : chain (flies i (code i c)) (before c) ss = true) (hball : 3 ≤ code i c)
    (hclear : ∀ q, onBoard i q = true → (code i q = 1 ∨ 3 ≤ code i q) →
      chain (clear i q) (before c) ss = true)
    (hnd : (path (cell c) (code i c - 2) (dirs ss)).Nodup) :
    LegalShots i c (dirs ss) := by
  have cell_inj : Function.Injective cell :=
    Prod.map_injective.2 ⟨Nat.cast_injective, Nat.cast_injective⟩
  have hne := shots_ne_nil h
  have h₀ : nextNo (before c) = 0 := rfl
  have hlen := length_le h (by rw [h₀]; omega)
  rw [h₀] at hlen
  have hstops := stops_eq (before c) ss h
  rw [h₀, Nat.sub_zero] at hstops
  have hlast : (path (cell c) (code i c - 2) (dirs ss)).getLast? =
      some (cell (ss.getLast hne).1) := path_getLast? h hne
  refine ⟨?_, ?_, fun q hq => ?_, fun q hq hw => ?_, ?_, fun q hq => ?_⟩
  · simp only [dirs, List.length_map]
    exact List.length_pos_of_ne_nil hne
  · simp only [dirs, List.length_map]
    omega
  · obtain ⟨q', rfl, hq'⟩ := path_onBoard h hc hq
    simp only [onBoard, Bool.and_eq_true, decide_eq_true_eq] at hq'
    simp only [InGrid, cell]
    omega
  · change q ∈ stops (cell (before c).1) _ _ at hq
    rw [hstops, List.mem_map] at hq
    obtain ⟨s, hs, rfl⟩ := hq
    obtain ⟨q', hq', hqe⟩ := List.mem_map.mp hw
    obtain rfl := cell_inj hqe
    exact (stops_onBoard h s hs).2 (mem_water.mp hq').2
  · refine ⟨(ss.getLast hne).1, mem_holes.2 ⟨(stops_onBoard h _ (List.getLast_mem hne)).1,
      (last_hole h).1 hne⟩, ?_⟩
    change (stops (cell (before c).1) _ _).getLast? = _
    rw [hstops, List.getLast?_map, List.getLast?_eq_some_getLast hne]
    rfl
  · have hq₁ := List.mem_of_mem_dropLast hq
    obtain ⟨q', rfl, hq'⟩ := path_onBoard h hc hq₁
    obtain ⟨pr, hpr, q'', hq'', hbox⟩ :=
      (mem_path h (cell q')).1 hq₁
    obtain rfl := cell_inj hq''
    have hcl : ∀ (hq1 : code i q' = 1 ∨ 3 ≤ code i q'), code i q' = 1 ∧ pr.2.1 = q' := by
      intro hq1
      have := (chain_iff _ _ _).1 (hclear q' hq' hq1) pr (mem_zip_after hpr)
      have hd := (numbered h pr.2 (List.of_mem_zip hpr).2).2
      simp only [clear, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, hbox,
        Bool.not_true, Bool.false_eq_true, or_false] at this
      rcases this with h4 | h'
      · omega
      · exact h'
    have key : code i q' = 1 → False := by
      intro h1
      obtain ⟨-, hstop⟩ := hcl (Or.inl h1)
      rcases last_or_next (r := before c) (List.of_mem_zip hpr).2 with ⟨hne', he⟩ | ⟨s', hs'⟩
      · -- the last cell of a path without repeats is not among the others
        have hpne : path (cell c) (code i c - 2) (dirs ss) ≠ [] :=
          List.ne_nil_of_mem (List.mem_of_mem_dropLast hq)
        have hsplit := List.dropLast_append_getLast hpne
        rw [List.getLast?_eq_some_getLast hpne, Option.some_inj] at hlast
        rw [← hsplit, hlast, List.nodup_append] at hnd
        refine hnd.2.2 _ hq _ (List.mem_singleton_self _) ?_
        rw [← hstop, he]
      · have := (last_hole h).2 _ hs'
        have hd := (numbered h pr.2 (List.of_mem_zip hpr).2).2
        simp only at this
        rw [hstop] at this
        omega
    refine ⟨fun hh => ?_, fun hb => ?_⟩
    · obtain ⟨q₀, hq₀, he⟩ := List.mem_map.mp hh
      obtain rfl := cell_inj he
      exact key (mem_holes.mp hq₀).2
    · obtain ⟨q₀, hq₀, he⟩ := List.mem_map.mp hb
      obtain rfl := cell_inj he
      have := (mem_balls.mp hq₀).2
      have := (hcl (Or.inr this)).1
      omega

/-! ### Soundness -/

/-- Accepted entries do not look like `afterEntry`. -/
private theorem not_end {i : Inst} {n : Entry} (h : entryOk i n = true) :
    n.2.head?.map (·.2.2) ≠ some 4 := by
  unfold entryOk at h
  split_ifs at h
  · match n with
    | (_, []) => simp
    | (p, s :: ss) =>
      intro hs
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hs
      simp [chain, flies, hs, before] at h
  · match n with
    | (_, []) => simp
    | (_, _ :: _) => simp at h

private theorem cells_nodup (i : Inst) : (cells i).Nodup := by
  rw [cells_eq]
  refine List.Nodup.map_on (fun k hk k' hk' he => ?_) List.nodup_range
  simp only [idx, Prod.mk.injEq] at he
  rw [← Nat.mod_add_div k (width i), ← Nat.mod_add_div k' (width i), he.1, he.2]

/-- The shots the certificate gives the ball on `c`. -/
private def planOf (G : List Entry) (c : ℕ × ℕ) : List (Fin 4) :=
  ((G.find? fun e => e.1 = c).map fun e => dirs e.2).getD []

private theorem planOf_eq {G : List Entry} (hG : (G.map Prod.fst).Nodup) {e : Entry}
    (he : e ∈ G) : planOf G e.1 = dirs e.2 := by
  obtain ⟨f, hf⟩ : ∃ f, G.find? (fun e' => e'.1 = e.1) = some f :=
    Option.isSome_iff_exists.mp (List.find?_isSome.2 ⟨e, he, by simp⟩)
  have hf₁ := List.mem_of_find?_eq_some hf
  have hf₂ : f.1 = e.1 := by simpa using List.find?_some hf
  obtain rfl := List.inj_on_of_nodup_map hG hf₁ he hf₂
  simp [planOf, hf]

private theorem feasible_of_test {i : Inst} {G : List Entry} (h : test i G = true) :
    WellFormed i ∧ HerugolfFeasible i := by
  have cell_inj : Function.Injective cell :=
    Prod.map_injective.2 ⟨Nat.cast_injective, Nat.cast_injective⟩
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hh, hw⟩, hrect⟩, hG⟩, hent⟩, hpass⟩, hdisj⟩, hholes⟩ := h
  -- The entries are on the cells of the board, each once.
  have hcells : G.map Prod.fst = cells i := by
    match G, hG with
    | e :: es, hG =>
      simp only [gridOk, Bool.and_eq_true, decide_eq_true_eq] at hG
      have he : e.1 = idx (width i) 0 := by rw [hG.1]; simp [idx]
      obtain ⟨h₁, h₂⟩ := grid_cells 0 e es he
        (fun n hn => not_end (hent n (List.mem_cons_of_mem _ hn))) hG.2
      rw [h₁, cells_eq, ← h₂, Nat.zero_add, List.range_eq_range']
  have hkeys : (G.map Prod.fst).Nodup := hcells ▸ cells_nodup i
  have hentry {q : ℕ × ℕ} (hq : onBoard i q = true) : ∃ e ∈ G, e.1 = q := by
    have : q ∈ G.map Prod.fst := hcells ▸ mem_cells.2 hq
    simpa using this
  have hon {e : Entry} (he : e ∈ G) : onBoard i e.1 = true :=
    mem_cells.1 (hcells ▸ List.mem_map_of_mem he)
  have hchain {e : Entry} (he : e ∈ G) (hb : 3 ≤ code i e.1) :
      chain (flies i (code i e.1)) (before e.1) e.2 = true := by
    have := hent e he
    simpa [entryOk, hb] using this
  have hnone {e : Entry} (he : e ∈ G) (hb : ¬ 3 ≤ code i e.1) : e.2 = [] := by
    have := hent e he
    simpa [entryOk, hb] using this
  -- The checks on pairs of shots.
  have hclear {e f : Entry} (he : e ∈ G) (hq : code i e.1 = 1 ∨ 3 ≤ code i e.1) (hf : f ∈ G) :
      chain (clear i e.1) (before f.1) f.2 = true := by
    have := hpass e he
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.all_eq_true] at this
    rcases this with ⟨h₁, h₂⟩ | h
    · omega
    · exact h f hf
  have hapart {e f : Entry} (he : e ∈ G) (hf : f ∈ G) {pr pr' : Shot × Shot}
      (hpr : pr ∈ (before e.1 :: e.2).zip e.2) (hpr' : pr' ∈ (before f.1 :: f.2).zip f.2) :
      apart e.1 pr.1 pr.2 f.1 pr'.1 pr'.2 = true := by
    have := (chain_iff _ _ _).1 (hdisj e he) pr (mem_zip_after hpr)
    simp only [List.all_eq_true] at this
    exact (chain_iff _ _ _).1 (this f hf) pr' (mem_zip_after hpr')
  -- No shot covers a ball's own cell.
  have hfree {e f : Entry} (he : e ∈ G) (hb : 3 ≤ code i e.1) (hf : f ∈ G)
      (hbf : 3 ≤ code i f.1) :
      cell e.1 ∉ path (cell f.1) (code i f.1 - 2) (dirs f.2) := by
    intro hq
    obtain ⟨pr, hpr, q', hq', hbox⟩ :=
      (mem_path (hchain hf hbf) (cell e.1)).1 hq
    obtain rfl := cell_inj hq'
    have := (chain_iff _ _ _).1 (hclear he (Or.inr hb) hf) pr (mem_zip_after hpr)
    have hd := (numbered (hchain hf hbf) pr.2 (List.of_mem_zip hpr).2).2
    simp only [clear, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, hbox,
      Bool.not_true, Bool.false_eq_true, or_false] at this
    omega
  -- Shots of different balls, or with different numbers, cover different cells.
  have hsep {e f : Entry} (he : e ∈ G) (hb : 3 ≤ code i e.1) (hf : f ∈ G)
      (hbf : 3 ≤ code i f.1) {pr pr' : Shot × Shot}
      (hpr : pr ∈ (before e.1 :: e.2).zip e.2) (hpr' : pr' ∈ (before f.1 :: f.2).zip f.2)
      (hne : e.1 ≠ f.1 ∨ pr.2.2.1 ≠ pr'.2.2.1) :
      meets (lo pr.2.2.2 pr.1.1 pr.2.1) (hi pr.2.2.2 pr.1.1 pr.2.1)
        (lo pr'.2.2.2 pr'.1.1 pr'.2.1) (hi pr'.2.2.2 pr'.1.1 pr'.2.1) = false := by
    have := hapart he hf hpr hpr'
    have hd := (numbered (hchain he hb) pr.2 (List.of_mem_zip hpr).2).2
    have hd' := (numbered (hchain hf hbf) pr'.2 (List.of_mem_zip hpr').2).2
    simp only [apart, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      Bool.not_eq_true'] at this
    rcases this with ((h4 | h4) | ⟨h₁, h₂⟩) | hm
    · omega
    · omega
    · rcases hne with hne | hne
      · exact absurd h₁ hne
      · exact absurd h₂ hne
    · exact hm
  have hpathnd {e : Entry} (he : e ∈ G) (hb : 3 ≤ code i e.1) :
      (path (cell e.1) (code i e.1 - 2) (dirs e.2)).Nodup :=
    path_nodup (hchain he hb) fun _ hp _ hp' ht => hsep he hb he hb hp hp' (Or.inr ht)
  refine ⟨⟨hh, hw, hrect⟩, planOf G, fun c hc => ?_, ?_, fun q hq => ?_⟩
  · obtain ⟨hcb, hc3⟩ := mem_balls.1 hc
    obtain ⟨f, hf, rfl⟩ := hentry hcb
    rw [planOf_eq hkeys hf]
    refine legal hcb (hchain hf hc3) hc3 (fun q hq hcode => ?_) (hpathnd hf hc3)
    obtain ⟨e, he, rfl⟩ := hentry hq
    exact hclear he hcode hf
  · have hballs : balls i = (G.filter fun e => decide (3 ≤ code i e.1)).map Prod.fst := by
      rw [balls, ← hcells, List.filter_map]
      rfl
    have hsub := (List.filter_sublist (p := fun e : Entry => decide (3 ≤ code i e.1)) (l := G))
    have hmem {x : Entry} (hx : x ∈ G.filter fun e => decide (3 ≤ code i e.1)) :
        x ∈ G ∧ 3 ≤ code i x.1 := by simpa using List.mem_filter.mp hx
    rw [hballs, List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨hxG, hxb⟩ := hmem hx
      rw [planOf_eq hkeys hxG]
      exact List.nodup_cons.2 ⟨hfree hxG hxb hxG hxb, hpathnd hxG hxb⟩
    · have hnd := hkeys.sublist (hsub.map Prod.fst)
      refine (List.pairwise_map.1 hnd).imp_of_mem fun hx hy hne => ?_
      obtain ⟨hxG, hxb⟩ := hmem hx
      obtain ⟨hyG, hyb⟩ := hmem hy
      simp only [Function.onFun]
      rw [planOf_eq hkeys hxG, planOf_eq hkeys hyG, List.disjoint_left]
      intro q hqx hqy
      rcases List.mem_cons.mp hqx with rfl | hqx <;> rcases List.mem_cons.mp hqy with hqy | hqy
      · exact hne (cell_inj hqy)
      · exact hfree hxG hxb hyG hyb hqy
      · rw [hqy] at hqx
        exact hfree hyG hyb hxG hxb hqx
      · obtain ⟨pr, hpr, q₁, rfl, h₁⟩ :=
          (mem_path (hchain hxG hxb) q).1 hqx
        obtain ⟨pr', hpr', q₂, hq₂, h₂⟩ :=
          (mem_path (hchain hyG hyb) _).1 hqy
        obtain rfl := cell_inj hq₂
        have := hsep hxG hxb hyG hyb hpr hpr' (Or.inl hne)
        rw [meets_of_mem h₁ h₂] at this
        exact Bool.noConfusion this
  · obtain ⟨hqb, hq1⟩ := mem_holes.1 hq
    obtain ⟨e, he, rfl⟩ := hentry hqb
    have := hholes e he
    simp only [hq1, decide_true, Bool.not_true, Bool.false_or, List.any_eq_true,
      decide_eq_true_eq] at this
    obtain ⟨f, hf, s, hs, hse⟩ := this
    have hbf : 3 ≤ code i f.1 := by
      by_contra hb
      rw [hnone hf hb] at hs
      exact List.not_mem_nil hs
    refine ⟨f.1, mem_balls.2 ⟨hon hf, hbf⟩, ?_⟩
    rw [planOf_eq hkeys hf]
    have hs' := stops_eq (before f.1) f.2 (hchain hf hbf)
    change (stops (cell (before f.1).1) (code i f.1 - 2 - nextNo (before f.1)) _).getLast? = _
    rw [hs', List.getLast?_map]
    rcases last_or_next (r := before f.1) hs with ⟨hne, hl⟩ | ⟨s', hs''⟩
    · rw [List.getLast?_eq_some_getLast hne, ← hl]
      simp [hse]
    · have := (last_hole (hchain hf hbf)).2 _ hs''
      have hd := (numbered (hchain hf hbf) s hs).2
      simp only at this
      rw [hse] at this
      omega

/-! ### Completeness -/

/-- The certificate shots of a ball at `p` with shots `ds`, the next of length `ℓ` and number
`t`. -/
private def records : ℤ × ℤ → ℕ → ℕ → List (Fin 4) → List Shot
  | _, _, _, [] => []
  | p, ℓ, t, d :: ds =>
    (((step p ℓ d).1.toNat, (step p ℓ d).2.toNat), t, d.val) ::
      records (step p ℓ d) (ℓ - 1) (t + 1) ds

/-- The rules for the shots `ds` of a ball at `q`, the next of length `ℓ`: positive lengths,
covered cells on the board, no stop on water, the last stop on a hole, and no covered cell before
it a hole. -/
private def Fine (i : Inst) (q : ℤ × ℤ) (ℓ : ℕ) (ds : List (Fin 4)) : Prop :=
  ds.length ≤ ℓ ∧ (∀ x ∈ path q ℓ ds, InGrid i x) ∧ (∀ x ∈ stops q ℓ ds, x ∉ (water i).map cell) ∧
    (∀ x, (stops q ℓ ds).getLast? = some x → ∃ y ∈ holes i, x = cell y) ∧
    ∀ x ∈ (path q ℓ ds).dropLast, x ∉ (holes i).map cell

private theorem fine_tail {i : Inst} {q : ℤ × ℤ} {ℓ : ℕ} {d : Fin 4} {ds : List (Fin 4)}
    (h : Fine i q ℓ (d :: ds)) : Fine i (step q ℓ d) (ℓ - 1) ds := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  simp only [List.length_cons] at h₁
  refine ⟨by omega, fun x hx => h₂ x (by rw [path]; exact List.mem_append_right _ hx),
    fun x hx => h₃ x (by rw [stops]; exact List.mem_cons_of_mem _ hx), fun x hx => ?_,
    fun x hx => h₅ x ?_⟩
  · apply h₄ x
    rw [stops, List.getLast?_cons]
    cases hs : stops (step q ℓ d) (ℓ - 1) ds with
    | nil => simp [hs] at hx
    | cons y ys =>
      rw [hs] at hx
      rw [hx]
      rfl
  · rw [path]
    cases hp : path (step q ℓ d) (ℓ - 1) ds with
    | nil => simp [hp] at hx
    | cons y ys =>
      rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), ← hp]
      exact List.mem_append_right _ hx

private theorem onBoard_toNat {i : Inst} {x : ℤ × ℤ} (hx : InGrid i x) :
    onBoard i (x.1.toNat, x.2.toNat) = true := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
  simp only [onBoard, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- The certificate shots of a ball pass `chain (flies i c)`. -/
private theorem chain_records {i : Inst} {c : ℕ} :
    ∀ (r : Shot) (ds : List (Fin 4)), Fine i (cell r.1) (c - 2 - nextNo r) ds →
      (r.2.2 = 5 ∨ r.2.2 < 4) → (r.2.2 = 5 → ds ≠ []) →
      (r.2.2 ≠ 5 → ds ≠ [] → code i r.1 ≠ 1) → (r.2.2 ≠ 5 → ds = [] → code i r.1 = 1) →
      chain (flies i c) r (records (cell r.1) (c - 2 - nextNo r) (nextNo r) ds) = true
  | r, [], _, hr, h5, _, hl => by
    have h5' : r.2.2 ≠ 5 := fun h => h5 h rfl
    simp only [records, chain, flies, after, reduceIte, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    exact ⟨by omega, h5', hl h5' rfl⟩
  | r, d :: ds, hf, hr, _, hn, _ => by
    have cell_inj : Function.Injective cell :=
      Prod.map_injective.2 ⟨Nat.cast_injective, Nat.cast_injective⟩
    -- the first shot of length `m + 1` ends on its own last cell
    have step_mem (q : ℤ × ℤ) (m : ℕ) (d : Fin 4) (ds : List (Fin 4)) :
        step q (m + 1) d ∈ path q (m + 1) (d :: ds) := by
      simp [path, shot, step, List.range_succ]
    have hfine := hf
    obtain ⟨hlen, hgrid, hwater, hhole, hdrop⟩ := hf
    simp only [List.length_cons] at hlen
    have hℓ : 0 < c - 2 - nextNo r := by omega
    obtain ⟨m, hm⟩ : ∃ m, c - 2 - nextNo r = m + 1 := ⟨c - 2 - nextNo r - 1, by omega⟩
    have hst : InGrid i (step (cell r.1) (c - 2 - nextNo r) d) :=
      hgrid _ (by rw [hm]; exact step_mem _ m d ds)
    have htail := fine_tail hfine
    have hw :
        step (cell r.1) (c - 2 - nextNo r) d ∈ stops (cell r.1) (c - 2 - nextNo r) (d :: ds) := by
      rw [stops]
      exact List.mem_cons_self
    have hlast : ds = [] → (stops (cell r.1) (c - 2 - nextNo r) (d :: ds)).getLast? =
        some (step (cell r.1) (c - 2 - nextNo r) d) := by
      rintro rfl
      simp [stops]
    have hdl : ∀ d' ds', ds = d' :: ds' → step (cell r.1) (c - 2 - nextNo r) d ∈
        (path (cell r.1) (c - 2 - nextNo r) (d :: ds)).dropLast := by
      rintro d' ds' rfl
      simp only [List.length_cons] at hlen
      obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [hm, hk]
      -- the second arrow is nonempty, so `dropLast` keeps the whole first arrow
      have hne : path (step (cell r.1) (k + 1 + 1) d) (k + 1 + 1 - 1) (d' :: ds') ≠ [] :=
        List.ne_nil_of_mem (step_mem _ k d' ds')
      rw [path, List.dropLast_append_of_ne_nil hne]
      simp [shot, step, List.range_succ]
    rw [records]
    generalize hx : step (cell r.1) (c - 2 - nextNo r) d = x at hst htail hw hlast hdl
    have hcs : cell (x.1.toNat, x.2.toNat) = x := by
      obtain ⟨h₁, -, h₂, -⟩ := hst
      simp only [cell, Int.toNat_of_nonneg h₁, Int.toNat_of_nonneg h₂]
    have hd : d.val < 4 := d.isLt
    have hd5 : d.val ≠ 5 := by omega
    have hns : nextNo ((x.1.toNat, x.2.toNat), nextNo r, d.val) = nextNo r + 1 := by
      simp [nextNo, hd5]
    rw [chain, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · have h4 : d.val ≠ 4 := by omega
      simp only [flies, h4, ite_false, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not]
      refine ⟨by omega, ?_⟩
      simp only [follows, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not]
      refine ⟨⟨⟨⟨by simp [nextNo], ?_⟩, onBoard_toNat hst⟩, ?_⟩, ?_⟩
      · rw [← hcs] at hx
        simp only [step, cell, dir] at hx
        simp only [lands, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        refine ⟨by omega, ?_⟩
        match d, hx with
        | ⟨0, _⟩, hx => simp at hx ⊢; omega
        | ⟨1, _⟩, hx => simp at hx ⊢; omega
        | ⟨2, _⟩, hx => simp at hx ⊢; omega
        | ⟨3, _⟩, hx => simp at hx ⊢; omega
      · intro h2
        exact hwater x hw (List.mem_map.2 ⟨_, mem_water.2 ⟨onBoard_toNat hst, h2⟩, hcs⟩)
      · rcases hr with h5 | h4
        · exact Or.inl h5
        · exact Or.inr (hn (by omega) (List.cons_ne_nil _ _))
    · have e : c - 2 - (nextNo r + 1) = c - 2 - nextNo r - 1 := by omega
      have := chain_records ((x.1.toNat, x.2.toNat), nextNo r, d.val) ds
        (by rw [hcs, hns, e]; exact htail) (Or.inr hd) (fun h => absurd h hd5)
        (fun _ hne => ?_) (fun _ he => ?_)
      · rw [hcs, hns, e] at this
        exact this
      · obtain ⟨d', ds', rfl⟩ := List.exists_cons_of_ne_nil hne
        intro h1
        exact hdrop x (hdl d' ds' rfl)
          (List.mem_map.2 ⟨_, mem_holes.2 ⟨onBoard_toNat hst, h1⟩, hcs⟩)
      · obtain ⟨y, hy, hxy⟩ := hhole x (hlast he)
        rw [← hcs] at hxy
        obtain rfl := cell_inj hxy
        exact (mem_holes.1 hy).2

private theorem dirs_records : ∀ (p : ℤ × ℤ) (ℓ t : ℕ) (ds : List (Fin 4)),
    dirs (records p ℓ t ds) = ds
  | _, _, _, [] => rfl
  | p, ℓ, t, d :: ds => by
    rw [records, dirs, List.map_cons, ← dirs, dirs_records]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt d.isLt)

/-- A cell a shot covers before its stop is covered before the ball's last cell. -/
private theorem interior {i : Inst} {c : ℕ} :
    ∀ {r : Shot} {ss : List Shot}, chain (flies i c) r ss = true →
      ∀ p ∈ (r :: ss).zip ss, ∀ y ∈ shot (cell p.1.1) (c - 2 - p.2.2.1) (dirOf p.2.2.2),
        y ≠ cell p.2.1 → y ∈ (path (cell r.1) (c - 2 - nextNo r) (dirs ss)).dropLast
  | _, [], _ => by simp
  | r, s :: ss, h => by
    obtain ⟨hf, hc⟩ := follows_of_chain h
    obtain ⟨ht, hl, -⟩ := follows_parts hf
    obtain ⟨hd, hlt, hstep⟩ := lands_step hl
    have h5 : s.2.2 ≠ 5 := by omega
    have hn : c - 2 - s.2.1 - 1 = c - 2 - nextNo s := by
      simp only [nextNo, h5, ite_false]
      omega
    intro p hp y hy hne
    rw [dirs, List.map_cons, path, ← ht, hstep, hn, ← dirs]
    rw [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · obtain ⟨m, hm⟩ : ∃ m, c - 2 - s.2.1 = m + 1 := ⟨c - 2 - s.2.1 - 1, by omega⟩
      -- a shot one cell longer covers one more cell, its stop
      have shot_succ (p : ℤ × ℤ) (ℓ : ℕ) (d : Fin 4) :
          shot p (ℓ + 1) d = shot p ℓ d ++ [step p (ℓ + 1) d] := by
        simp [shot, step, List.range_succ]
      simp only at hy hne
      rw [hm, shot_succ, ← hm, hstep, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · rw [hm, shot_succ, ← hm, hstep, List.append_assoc, List.singleton_append,
          List.dropLast_append_cons]
        exact List.mem_append_left _ hy
      · exact absurd rfl hne
    · have := interior hc p hp y hy hne
      rw [List.dropLast_append_of_ne_nil (List.ne_nil_of_mem (List.mem_of_mem_dropLast this))]
      exact List.mem_append_right _ this

private theorem chain_true {P : Shot → Shot → Bool} (h : ∀ r s, P r s = true) :
    ∀ (r : Shot) (ss : List Shot), chain P r ss = true
  | r, [] => h r after
  | r, s :: ss => by rw [chain, h, chain_true h s ss]; rfl

private theorem mem_zip_after_cases {r : Shot} {ss : List Shot} {p : Shot × Shot}
    (h : p ∈ (r :: ss).zip (ss ++ [after])) : p.2 = after ∨ p ∈ (r :: ss).zip ss := by
  induction ss generalizing r with
  | nil =>
    simp only [List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false] at h
    exact Or.inl (by rw [h])
  | cons s ss ih =>
    rw [List.cons_append, List.zip_cons_cons, List.mem_cons] at h
    rw [List.zip_cons_cons, List.mem_cons]
    rcases h with rfl | h
    · exact Or.inr (Or.inl rfl)
    · rcases ih h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

private theorem fine_of_legal {i : Inst} {c : ℕ × ℕ} {ds : List (Fin 4)}
    (h : LegalShots i c ds) : Fine i (cell c) (code i c - 2) ds := by
  obtain ⟨-, h₂, h₃, h₄, ⟨q, hq, hl⟩, h₆⟩ := h
  exact ⟨h₂, h₃, h₄, fun x hx => ⟨q, hq, by rw [hl] at hx; exact (Option.some.inj hx).symm⟩,
    fun x hx => (h₆ x hx).1⟩

/-- Entries on the cells numbered from `k` to the last pass `grid`. -/
private theorem grid_range {i : Inst} (hw : 0 < width i) (X : ℕ × ℕ → List Shot)
    (hX : ∀ q, (X q).head?.map (·.2.2) ≠ some 4) :
    ∀ (n k : ℕ), k + n + 1 = i.length * width i →
      grid i (idx (width i) k, X (idx (width i) k))
        ((List.range' (k + 1) n).map fun j => (idx (width i) j, X (idx (width i) j))) = true
  | 0, k, hk => by
    have hh : 0 < i.length := by
      rcases Nat.eq_zero_or_pos i.length with h0 | h0
      · rw [h0, Nat.zero_mul] at hk; omega
      · exact h0
    have hle := Nat.le_mul_of_pos_right (width i) hh
    have hc := Nat.mul_comm (width i) i.length
    have e : k / width i = i.length - 1 ∧ k % width i = width i - 1 :=
      (Nat.div_mod_unique hw).2 ⟨by rw [Nat.mul_sub_one]; omega, by omega⟩
    simp only [List.range'_zero, List.map_nil, grid, nextOk, afterEntry, List.head?_cons,
      Option.map_some, after, reduceIte, onBoard, idx, e, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
    omega
  | n + 1, k, hk => by
    rw [List.range'_succ, List.map_cons, grid, Bool.and_eq_true]
    refine ⟨?_, grid_range hw X hX n (k + 1) (by omega)⟩
    have hk' : k < i.length * width i := by omega
    have h₁ : k % width i < width i := Nat.mod_lt _ hw
    have h₂ : k / width i < i.length := (Nat.div_lt_iff_lt_mul hw).2 hk'
    simp only [nextOk, hX, ite_false, onBoard, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨h₁, h₂⟩, ?_⟩
    by_cases hx : (idx (width i) k).1 + 1 < width i
    · simp [hx, idx_succ_of_lt hx]
    · have hx' : (idx (width i) k).1 + 1 = width i := by simp only [idx] at hx ⊢; omega
      simp [hx, idx_succ_of_eq hx']

/-- The shots of the ball on `c` under the shots `plan`, as certificate shots. -/
private def shotsOf (i : Inst) (plan : ℕ × ℕ → List (Fin 4)) (c : ℕ × ℕ) : List Shot :=
  if 3 ≤ code i c then records (cell c) (code i c - 2) 0 (plan c) else []

/-- The certificate for the shots `plan`: one entry per cell, in row-major order. -/
private def certOf (i : Inst) (plan : ℕ × ℕ → List (Fin 4)) : List Entry :=
  (cells i).map fun c => (c, shotsOf i plan c)

private theorem shotsOf_head (i : Inst) (plan : ℕ × ℕ → List (Fin 4)) (c : ℕ × ℕ) :
    (shotsOf i plan c).head?.map (·.2.2) ≠ some 4 := by
  unfold shotsOf
  split_ifs
  · cases plan c with
    | nil => simp [records]
    | cons d ds =>
      have := d.isLt
      simp only [records, List.head?_cons, Option.map_some, ne_eq, Option.some.injEq]
      omega
  · simp

private theorem test_of_feasible {i : Inst} (hw : WellFormed i) {plan : ℕ × ℕ → List (Fin 4)}
    (hlegal : ∀ c ∈ balls i, LegalShots i c (plan c))
    (hnd : ((balls i).flatMap fun c => cell c :: path (cell c) (code i c - 2) (plan c)).Nodup)
    (hholes : ∀ q ∈ holes i, ∃ c ∈ balls i,
      (stops (cell c) (code i c - 2) (plan c)).getLast? = some (cell q)) :
    test i (certOf i plan) = true := by
  have cell_inj : Function.Injective cell :=
    Prod.map_injective.2 ⟨Nat.cast_injective, Nat.cast_injective⟩
  obtain ⟨hh, hwd, hrect⟩ := hw
  have hball {c : ℕ × ℕ} (hc : c ∈ balls i) :
      chain (flies i (code i c)) (before c) (shotsOf i plan c) = true := by
    simp only [shotsOf, (mem_balls.1 hc).2, ite_true]
    exact chain_records (before c) (plan c) (fine_of_legal (hlegal c hc)) (Or.inl rfl)
      (fun _ => List.ne_nil_of_length_pos (hlegal c hc).1) (fun h => absurd rfl h)
      (fun h => absurd rfl h)
  have hnone {c : ℕ × ℕ} (hc : ¬ 3 ≤ code i c) : shotsOf i plan c = [] := by
    simp [shotsOf, hc]
  have hdirs {c : ℕ × ℕ} (hc : 3 ≤ code i c) : dirs (shotsOf i plan c) = plan c := by
    simp [shotsOf, hc, dirs_records]
  have hpath {c : ℕ × ℕ} (hc : c ∈ balls i) :
      path (cell c) (code i c - 2) (plan c) = ((before c :: shotsOf i plan c).zip
        (shotsOf i plan c)).flatMap fun p => shot (cell p.1.1) (code i c - 2 - p.2.2.1)
          (dirOf p.2.2.2) := by
    rw [← path_eq (before c) _ (hball hc), ← hdirs (mem_balls.1 hc).2]
    rfl
  have hnd' := List.nodup_flatMap.1 hnd
  have hpathnd {c : ℕ × ℕ} (hc : c ∈ balls i) :
      (path (cell c) (code i c - 2) (plan c)).Nodup := (List.nodup_cons.1 (hnd'.1 c hc)).2
  have hsep {c c' : ℕ × ℕ} (hc : c ∈ balls i) (hc' : c' ∈ balls i) (hne : c ≠ c') :
      List.Disjoint (cell c :: path (cell c) (code i c - 2) (plan c))
        (cell c' :: path (cell c') (code i c' - 2) (plan c')) :=
    @List.Pairwise.forall _ _ _ ⟨fun _ _ h => List.disjoint_comm.1 h⟩ hnd'.2 _ hc _ hc' hne
  have hmemG {e : Entry} (he : e ∈ certOf i plan) : e.1 ∈ cells i ∧ e.2 = shotsOf i plan e.1 := by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    exact ⟨hc, rfl⟩
  have hinG {c : ℕ × ℕ} (hc : c ∈ cells i) : (c, shotsOf i plan c) ∈ certOf i plan :=
    List.mem_map_of_mem hc
  have hcell {q : ℕ × ℕ} {c : ℕ × ℕ} (hc : c ∈ balls i) {p : Shot × Shot}
      (hp : p ∈ (before c :: shotsOf i plan c).zip (shotsOf i plan c))
      (hq : cell q ∈ shot (cell p.1.1) (code i c - 2 - p.2.2.1) (dirOf p.2.2.2)) :
      cell q ∈ path (cell c) (code i c - 2) (plan c) := by
    rw [hpath hc, List.mem_flatMap]
    exact ⟨p, hp, hq⟩
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨hh, hwd⟩, hrect⟩, ?_⟩, fun e he => ?_⟩, fun e he => ?_⟩, fun e he => ?_⟩,
    fun e he => ?_⟩
  · -- the entries are on the cells, in row-major order
    obtain ⟨m, hm⟩ : ∃ m, i.length * width i = m + 1 :=
      ⟨i.length * width i - 1, by have := Nat.mul_pos hh hwd; omega⟩
    rw [certOf, cells_eq, hm, List.range_succ_eq_map, List.map_cons, List.map_cons,
      List.map_map, List.map_map]
    simp only [gridOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by simp [idx], ?_⟩
    have := grid_range hwd (shotsOf i plan) (shotsOf_head i plan) m 0 (by omega)
    rw [List.range'_eq_map_range] at this
    simpa [Function.comp_def, Nat.add_comm] using this
  · obtain ⟨hc, he2⟩ := hmemG he
    rw [entryOk, he2]
    split_ifs with h3
    · exact hball (mem_balls.2 ⟨mem_cells.1 hc, h3⟩)
    · rw [hnone h3]; rfl
  · obtain ⟨hq, -⟩ := hmemG he
    by_cases hqc : code i e.1 = 1 ∨ 3 ≤ code i e.1
    · refine Bool.or_eq_true_iff.2 (Or.inr ?_)
      simp only [List.all_eq_true]
      intro f hf
      obtain ⟨hfc, hf2⟩ := hmemG hf
      rw [hf2]
      by_cases h3 : 3 ≤ code i f.1
      · have hfb : f.1 ∈ balls i := mem_balls.2 ⟨mem_cells.1 hfc, h3⟩
        refine (chain_iff _ _ _).2 fun p hp => ?_
        rcases mem_zip_after_cases hp with h4 | hp
        · simp [clear, h4, after]
        · simp only [clear, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            Bool.and_eq_true]
          by_cases hin : inBox e.1 (lo p.2.2.2 p.1.1 p.2.1) (hi p.2.2.2 p.1.1 p.2.1) = true
          · have hl := (follows_parts (follows_of_mem (hball hfb) p hp)).2.1
            have hsh := (mem_shot hl (cell e.1)).2 ⟨e.1, rfl, hin⟩
            have hinpath := hcell hfb hp hsh
            have hlg := hlegal f.1 hfb
            have hdrop : cell e.1 ∉ (path (cell f.1) (code i f.1 - 2) (plan f.1)).dropLast := by
              intro hd
              obtain ⟨hh1, hb1⟩ := hlg.2.2.2.2.2 _ hd
              rcases hqc with hq1 | hq3
              · exact hh1 (List.mem_map.2 ⟨e.1, mem_holes.2 ⟨mem_cells.1 hq, hq1⟩, rfl⟩)
              · exact hb1 (List.mem_map.2 ⟨e.1, mem_balls.2 ⟨mem_cells.1 hq, hq3⟩, rfl⟩)
            by_cases heq : cell e.1 = cell p.2.1
            · refine Or.inr ⟨?_, (cell_inj heq).symm⟩
              -- a cell of the path outside its `dropLast` is its last cell
              have hl1 :
                  (path (cell f.1) (code i f.1 - 2) (plan f.1)).getLast? = some (cell e.1) := by
                have hne := List.ne_nil_of_mem hinpath
                have hsplit := List.dropLast_append_getLast hne
                rw [← hsplit, List.mem_append, List.mem_singleton] at hinpath
                rcases hinpath with hx | hx
                · exact absurd hx hdrop
                · rw [List.getLast?_eq_some_getLast hne, hx]
              have hne := shots_ne_nil (hball hfb)
              have hl2 : (path (cell f.1) (code i f.1 - 2) (plan f.1)).getLast? =
                  some (cell ((shotsOf i plan f.1).getLast hne).1) := by
                rw [← hdirs h3]
                exact path_getLast? (hball hfb) hne
              rw [hl1, Option.some.injEq] at hl2
              rw [cell_inj hl2]
              exact (last_hole (hball hfb)).1 hne
            · exfalso
              have := interior (hball hfb) p hp (cell e.1) hsh heq
              rw [hdirs h3] at this
              exact hdrop this
          · left
            have hd := (numbered (hball hfb) p.2 (List.of_mem_zip hp).2).2
            exact Or.inr (by simpa using hin)
      · rw [hnone h3]
        simp [chain, clear, after]
    · refine Bool.or_eq_true_iff.2 (Or.inl ?_)
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      omega
  · obtain ⟨hc, he2⟩ := hmemG he
    rw [he2]
    have hafter {r s : Shot} {p' : ℕ × ℕ} (hs : s = after) :
        ∀ (f : Entry), chain (apart e.1 r s f.1) (before f.1) f.2 = true :=
      fun f => chain_true (fun _ _ => by simp [apart, hs, after]) _ _
    by_cases h3 : 3 ≤ code i e.1
    · have heb : e.1 ∈ balls i := mem_balls.2 ⟨mem_cells.1 hc, h3⟩
      refine (chain_iff _ _ _).2 fun p hp => ?_
      simp only [List.all_eq_true]
      intro f hf
      rcases mem_zip_after_cases hp with h4 | hp
      · exact hafter (p' := e.1) h4 f
      obtain ⟨hfc, hf2⟩ := hmemG hf
      rw [hf2]
      by_cases h3' : 3 ≤ code i f.1
      · have hfb : f.1 ∈ balls i := mem_balls.2 ⟨mem_cells.1 hfc, h3'⟩
        refine (chain_iff _ _ _).2 fun p' hp' => ?_
        rcases mem_zip_after_cases hp' with h4 | hp'
        · simp [apart, h4, after]
        simp only [apart, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
          Bool.not_eq_true']
        by_cases hsame : e.1 = f.1 ∧ p.2.2.1 = p'.2.2.1
        · exact Or.inl (Or.inr hsame)
        right
        by_contra hm
        rw [Bool.not_eq_false] at hm
        have hl := (follows_parts (follows_of_mem (hball heb) p hp)).2.1
        have hl' := (follows_parts (follows_of_mem (hball hfb) p' hp')).2.1
        obtain ⟨q, hq₁, hq₂⟩ := mem_of_meets (box_nonempty hl) (box_nonempty hl') hm
        have hs₁ := (mem_shot hl (cell q)).2 ⟨q, rfl, hq₁⟩
        have hs₂ := (mem_shot hl' (cell q)).2 ⟨q, rfl, hq₂⟩
        by_cases hef : e.1 = f.1
        · have ht : p.2.2.1 ≠ p'.2.2.1 := fun ht => hsame ⟨hef, ht⟩
          have hnd₁ := hpathnd heb
          rw [hpath heb, List.nodup_flatMap] at hnd₁
          have hp'' : p' ∈ (before e.1 :: shotsOf i plan e.1).zip (shotsOf i plan e.1) := by
            rw [hef]; exact hp'
          have hpp : p ≠ p' := fun h => ht (by rw [h])
          have hdis := @List.Pairwise.forall _ _ _ ⟨fun _ _ h => List.disjoint_comm.1 h⟩
            hnd₁.2 _ hp _ hp'' hpp
          rw [← hef] at hs₂
          exact hdis hs₁ hs₂
        · exact hsep heb hfb hef (List.mem_cons_of_mem _ (hcell heb hp hs₁))
            (List.mem_cons_of_mem _ (hcell hfb hp' hs₂))
      · rw [hnone h3']
        simp [chain, apart, after]
    · rw [hnone h3]
      simp only [chain, List.all_eq_true]
      exact fun f _ => hafter (p' := e.1) rfl f
  · obtain ⟨hq, -⟩ := hmemG he
    refine Bool.or_eq_true_iff.2 ?_
    by_cases hq1 : code i e.1 = 1
    · right
      obtain ⟨c, hc, hl⟩ := hholes e.1 (mem_holes.2 ⟨mem_cells.1 hq, hq1⟩)
      have hs := stops_eq (before c) _ (hball hc)
      rw [hdirs (mem_balls.1 hc).2] at hs
      change stops (cell c) (code i c - 2) (plan c) = _ at hs
      rw [hs, List.getLast?_map] at hl
      obtain ⟨s, hs₁, hs₂⟩ : ∃ s ∈ shotsOf i plan c, cell s.1 = cell e.1 := by
        cases hlast : (shotsOf i plan c).getLast? with
        | none => rw [hlast] at hl; simp at hl
        | some s =>
          rw [hlast, Option.map_some, Option.some.injEq] at hl
          exact ⟨s, List.mem_of_getLast? hlast, hl⟩
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨(c, shotsOf i plan c), hinG (mem_cells.2 (mem_balls.1 hc).1), s, hs₁,
        cell_inj hs₂⟩
    · left
      simpa using hq1

/-! ### The test on encodings -/

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- A cell read from its encoding. -/
private def readCell (q : List Bool) : ℕ × ℕ := ⟨decodeNat (firstFrame q), decodeNat (afterFrame q)⟩

/-- A shot read from its encoding. -/
private def readShot (s : List Bool) : Shot := ⟨readCell (firstFrame s), readCell (afterFrame s)⟩

private theorem readCell_eq {q : List Bool} {p : ℕ × ℕ} (h : bitDecode q = some p) :
    readCell q = p := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := p.1) (b := p.2) h
  exact Prod.ext (ResourceConstrainedScheduling.decodeNat_eq_of_decode h₁)
    (ResourceConstrainedScheduling.decodeNat_eq_of_decode h₂)

private theorem readShot_eq {s : List Bool} {r : Shot} (h : bitDecode s = some r) :
    readShot s = r := by
  -- both halves of a shot are cells
  have halves := decode_pair_fields (a := r.1) (b := r.2) h
  exact Prod.ext (readCell_eq halves.1) (readCell_eq halves.2)

/-- `frameAt` on a decoded list, with the list's own default `d` past its end. -/
private theorem frameAt_getD {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) (j : List Bool) (d : α)
    (hd : bitDecode (α := α) [] = some d) :
    bitDecode (α := α) (frameAt j x) = some (as.getD (decodeNat j) d) := by
  by_cases hj : decodeNat j < as.length
  · rw [frameAt_decode h hj, List.getD_eq_getElem _ _ hj]
  -- Past the end the frame is empty, since `x` has one block per decoded entry.
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hlen := length_eq_of_mapM_eq_some bitDecode hm
  simp only [frameAt, hb]
  rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega), hd]

/-- The code of the encoded cell `q` on the encoded board `x`. -/
private def rawCode (x q : List Bool) : ℕ :=
  decodeNat (frameAt (firstFrame q) (frameAt (afterFrame q) x))

/-- `onBoard` on encodings. -/
private def rawOn (x q : List Bool) : Bool :=
  frameLt (firstFrame q) (frameAt [] x) && frameLt (afterFrame q) x

private theorem rawCode_eq {x : List Bool} {i : Inst} (hx : bitDecode x = some i) (q : List Bool) :
    rawCode x q = code i (readCell q) := by
  have hrow := frameAt_getD hx (afterFrame q) [] rfl
  have hcell := frameAt_getD hrow (firstFrame q) 0 rfl
  rw [rawCode, ResourceConstrainedScheduling.decodeNat_eq_of_decode hcell]
  rfl

private theorem row0_decode {x : List Bool} {i : Inst} (hx : bitDecode x = some i) :
    bitDecode (α := List ℕ) (frameAt [] x) = some (i.headD []) := by
  rw [frameAt_getD hx [] [] rfl]
  cases i <;> rfl

private theorem rawOn_eq {x : List Bool} {i : Inst} (hx : bitDecode x = some i) (q : List Bool) :
    rawOn x q = onBoard i (readCell q) := by
  rw [rawOn, onBoard, frameLt_decode (row0_decode hx), frameLt_decode hx]
  rfl

private theorem readStop_eq {r : List Bool} {r' : Shot} (h : bitDecode r = some r') :
    readCell (firstFrame r) = r'.1 :=
  readCell_eq (decode_pair_fields (a := r'.1) (b := r'.2) h).1

/-- `chain` as a check on every pair of consecutive shots. -/
private theorem chain_zip (P : Shot → Shot → Bool) (r : Shot) (ss : List Shot) :
    chain P r ss = (decide ((r :: ss).length = (ss ++ [after]).length) &&
      ((r :: ss).zip (ss ++ [after])).all fun p => P p.1 p.2) := by
  rw [Bool.eq_iff_iff, chain_iff, Bool.and_eq_true, List.all_eq_true]
  simp

/-- `chain` on encodings: the encoded shots `ss` of the ball on the encoded cell `p`. -/
private def rawChain (P : List Bool → List Bool → List Bool → Bool) (c p ss : List Bool) : Bool :=
  all2 P c (delimit (delimit p ++ bitEncode ((0, 5) : ℕ × ℕ)) ++ ss)
    (ss ++ delimit (bitEncode after))

private theorem rawChain_eq {P : List Bool → List Bool → List Bool → Bool} {Q : Shot → Shot → Bool}
    {c p ss : List Bool} {p' : ℕ × ℕ} {ss' : List Shot} (hp : bitDecode p = some p')
    (hss : bitDecode ss = some ss')
    (hPQ : ∀ a b a' b', bitDecode a = some a' → bitDecode b = some b' → P c a b = Q a' b') :
    rawChain P c p ss = chain Q (before p') ss' := by
  -- The block of `p` followed by the encoding of `(0, 5)` decodes, and its two fields are `p'` and
  -- `(0, 5)`.
  have hb : bitDecode (α := Shot) (delimit p ++ bitEncode ((0, 5) : ℕ × ℕ)) = some (before p') := by
    have hs := decode_pair_isSome (α := ℕ × ℕ) (β := ℕ × ℕ)
      (delimit p ++ bitEncode ((0, 5) : ℕ × ℕ))
    rw [firstFrame_delimit, afterFrame_delimit, BitstringEncoding.undelimit_delimit, hp,
      bitDecode_bitEncode] at hs
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (by simpa using hs)
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hv
    rw [firstFrame_delimit, hp] at h₁
    rw [afterFrame_delimit, bitDecode_bitEncode] at h₂
    rw [hv]
    exact congrArg some (Prod.ext (Option.some.inj h₁).symm (Option.some.inj h₂).symm)
  have hxs : bitDecode (α := List Shot)
      (delimit (delimit p ++ bitEncode ((0, 5) : ℕ × ℕ)) ++ ss) = some (before p' :: ss') := by
    rw [decode_list_delimit, hb, hss]
    rfl
  have hys :
      bitDecode (α := List Shot) (ss ++ delimit (bitEncode after)) = some (ss' ++ [after]) := by
    have := MaximumLeafSpanningTree.decode_shift hxs (bitDecode_bitEncode after)
    simpa [afterFrame_delimit] using this
  rw [rawChain, all2_decode hxs hys hPQ, chain_zip]

/-- `flies` on encodings: the context is the board, then the ball's code. -/
private def rawFlies (ctx r s : List Bool) : Bool :=
  !decide ((readShot r).2.2 = 4) &&
    if (readShot s).2.2 = 4 then
      !decide ((readShot r).2.2 = 5) && decide (rawCode (firstFrame ctx) (firstFrame r) = 1)
    else
      decide ((readShot s).2.1 = if (readShot r).2.2 = 5 then 0 else (readShot r).2.1 + 1) &&
        lands (decodeNat (afterFrame ctx)) (readShot s).2.1 (readShot s).2.2 (readShot r).1
          (readShot s).1 &&
        rawOn (firstFrame ctx) (firstFrame s) &&
        !decide (rawCode (firstFrame ctx) (firstFrame s) = 2) &&
        (decide ((readShot r).2.2 = 5) || !decide (rawCode (firstFrame ctx) (firstFrame r) = 1))

private theorem rawFlies_eq {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    (cw : List Bool) {r s : List Bool} {r' s' : Shot} (hr : bitDecode r = some r')
    (hs : bitDecode s = some s') :
    rawFlies (delimit x ++ cw) r s = flies i (decodeNat cw) r' s' := by
  simp only [rawFlies, firstFrame_delimit, afterFrame_delimit, rawCode_eq hx, rawOn_eq hx,
    readStop_eq hr, readStop_eq hs, readShot_eq hr, readShot_eq hs]
  rfl

/-- The encoded entry `n` starts with a shot of direction `4`. -/
private def rawEnd (n : List Bool) : Bool :=
  frameLt [] (afterFrame n) &&
    decide (decodeNat (afterFrame (afterFrame (frameAt [] (afterFrame n)))) = 4)

private theorem rawEnd_eq {n : List Bool} {n' : Entry} (h : bitDecode n = some n') :
    rawEnd n = decide (n'.2.head?.map (·.2.2) = some 4) := by
  have h₀ : decodeNat [] = 0 := rfl
  obtain ⟨-, h₂⟩ := decode_pair_fields (a := n'.1) (b := n'.2) h
  rw [rawEnd, frameLt_decode h₂]
  cases hn : n'.2 with
  | nil => simp
  | cons s ss =>
    rw [hn] at h₂
    have := frameAt_decode h₂ (j := []) (by rw [h₀]; simp)
    simp only [h₀, List.getElem_cons_zero] at this
    have hd : decodeNat (afterFrame (afterFrame (frameAt [] (afterFrame n)))) = s.2.2 :=
      congrArg (fun r : Shot => r.2.2) (readShot_eq this)
    simp [hd, h₀]

/-- `nextOk` on encodings, on the encoded board `x`. -/
private def rawNext (x e n : List Bool) : Bool :=
  rawOn x (firstFrame e) &&
    if rawEnd n then
      !frameLt (encodeNat ((readCell (firstFrame e)).1 + 1)) (frameAt [] x) &&
        !frameLt (encodeNat ((readCell (firstFrame e)).2 + 1)) x
    else if frameLt (encodeNat ((readCell (firstFrame e)).1 + 1)) (frameAt [] x) then
      decide ((readCell (firstFrame n)).1 = (readCell (firstFrame e)).1 + 1) &&
        decide ((readCell (firstFrame n)).2 = (readCell (firstFrame e)).2)
    else
      decide ((readCell (firstFrame n)).1 = 0) &&
        decide ((readCell (firstFrame n)).2 = (readCell (firstFrame e)).2 + 1)

private theorem readEntry_eq {e : List Bool} {e' : Entry} (h : bitDecode e = some e') :
    readCell (firstFrame e) = e'.1 :=
  readCell_eq (decode_pair_fields (a := e'.1) (b := e'.2) h).1

private theorem rawNext_eq {x : List Bool} {i : Inst} (hx : bitDecode x = some i) {e n : List Bool}
    {e' n' : Entry} (he : bitDecode e = some e') (hn : bitDecode n = some n') :
    rawNext x e n = nextOk i e' n' := by
  simp only [rawNext, nextOk, rawOn_eq hx, rawEnd_eq hn, readEntry_eq he, readEntry_eq hn,
    frameLt_decode (row0_decode hx), frameLt_decode hx, decode_encodeNat, width,
    decide_eq_true_eq]
  by_cases h1 : n'.2.head?.map (·.2.2) = some 4
  · simp only [h1, ite_true]
    rfl
  · by_cases h2 : e'.1.1 + 1 < (i.headD []).length
    · simp only [h1, h2, ite_true, ite_false]
    · simp only [h1, h2, ite_false]

/-- `grid` as a check on every pair of consecutive entries. -/
private theorem grid_zip (i : Inst) (e : Entry) (es : List Entry) :
    grid i e es = (decide ((e :: es).length = (es ++ [afterEntry]).length) &&
      ((e :: es).zip (es ++ [afterEntry])).all fun p => nextOk i p.1 p.2) := by
  induction es generalizing e with
  | nil =>
    simp only [grid, List.length_cons, List.length_nil, zero_add, List.nil_append, decide_true,
      List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true,
      Bool.true_and]
  | cons n ns ih =>
    rw [grid, ih]
    simp only [List.length_cons, List.length_append, List.length_nil, zero_add,
      decide_true, Bool.true_and, List.cons_append, List.zip_cons_cons, List.all_cons]

/-- `entryOk` on encodings, on the encoded board `x`. -/
private def rawEntry (x e : List Bool) : Bool :=
  if 3 ≤ rawCode x (firstFrame e) then
    rawChain rawFlies
      (delimit x ++ frameAt (firstFrame (firstFrame e)) (frameAt (afterFrame (firstFrame e)) x))
      (firstFrame e) (afterFrame e)
  else !frameLt [] (afterFrame e)

private theorem rawEntry_eq {x : List Bool} {i : Inst} (hx : bitDecode x = some i) {e : List Bool}
    {e' : Entry} (he : bitDecode e = some e') : rawEntry x e = entryOk i e' := by
  have h₀ : decodeNat [] = 0 := rfl
  obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := e'.1) (b := e'.2) he
  have hc : rawCode x (firstFrame e) = code i e'.1 := by rw [rawCode_eq hx, readEntry_eq he]
  rw [rawEntry, entryOk, hc]
  split_ifs
  · exact rawChain_eq h₁ h₂ fun a b a' b' ha hb => by
      rw [rawFlies_eq hx _ ha hb]
      exact congrArg (fun c => flies i c a' b') hc
  · rw [frameLt_decode h₂]
    cases e'.2 <;> simp [h₀]

/-- `clear` on encodings: the context is the board, then the encoded cell `q`. -/
private def rawClear (ctx r s : List Bool) : Bool :=
  decide ((readShot s).2.2 = 4) ||
    !inBox (readCell (afterFrame ctx)) (lo (readShot s).2.2 (readShot r).1 (readShot s).1)
      (hi (readShot s).2.2 (readShot r).1 (readShot s).1) ||
    (decide (rawCode (firstFrame ctx) (afterFrame ctx) = 1) &&
      decide ((readShot s).1 = readCell (afterFrame ctx)))

/-- The pass-over check for the entry `e` on encodings: the context is the board, then the
certificate. -/
private def rawPass (xw e : List Bool) : Bool :=
  (!decide (rawCode (firstFrame xw) (firstFrame e) = 1) &&
      !decide (3 ≤ rawCode (firstFrame xw) (firstFrame e))) ||
    allF (fun c f => rawChain rawClear c (firstFrame f) (afterFrame f))
      (delimit (firstFrame xw) ++ firstFrame e) (afterFrame xw)

/-- `apart` on encodings: the context holds the cell of the first ball and its pair of shots, then
the cell of the second ball. -/
private def rawApart (ctx r' s' : List Bool) : Bool :=
  apart (readCell (firstFrame (firstFrame ctx)))
    (readShot (firstFrame (afterFrame (firstFrame ctx))))
    (readShot (afterFrame (afterFrame (firstFrame ctx)))) (readCell (afterFrame ctx)) (readShot r')
    (readShot s')

/-- The shots `s` after `r` of the ball on an entry are apart from every shot of every ball: the
context is the certificate, then the entry's cell. -/
private def rawApartAll (ctx r s : List Bool) : Bool :=
  allF (fun c f => rawChain rawApart (delimit c ++ firstFrame f) (firstFrame f) (afterFrame f))
    (delimit (afterFrame ctx) ++ (delimit r ++ s)) (firstFrame ctx)

/-- The hole check for the entry `e` on encodings: the context is the board, then the
certificate. -/
private def rawHole (xw e : List Bool) : Bool :=
  !decide (rawCode (firstFrame xw) (firstFrame e) = 1) ||
    anyF (fun q f => anyF (fun q' s => decide (readCell (firstFrame s) = readCell q')) q
      (afterFrame f)) (firstFrame e) (afterFrame xw)

/-- The verifier's test on encodings: both parts decode, and the certificate passes the test. -/
private def rawTest (x w : List Bool) : Bool :=
  (bitDecode (α := Inst) x).isSome && (bitDecode (α := List Entry) w).isSome &&
    frameLt [] x && frameLt [] (frameAt [] x) &&
    allF (fun r₀ r => all2 (fun _ _ _ => true) [] r r₀) (frameAt [] x) x &&
    (frameLt [] w && decide (readCell (firstFrame (frameAt [] w)) = (0, 0)) &&
      all2 rawNext x w (afterFrame w ++ delimit (bitEncode afterEntry))) &&
    allF rawEntry x w &&
    allF rawPass (delimit x ++ w) w &&
    allF (fun c e => rawChain rawApartAll (delimit c ++ firstFrame e) (firstFrame e) (afterFrame e))
      w w &&
    allF rawHole (delimit x ++ w) w

private theorem rawTest_eq {x w : List Bool} {i : Inst} {G : List Entry} (hx : bitDecode x = some i)
    (hw : bitDecode w = some G) : rawTest x w = test i G := by
  have h₀ : decodeNat [] = 0 := rfl
  have hrow := row0_decode hx
  have hboard : allF (fun r₀ r => all2 (fun _ _ _ => true) [] r r₀) (frameAt [] x) x =
      i.all fun r => decide (r.length = width i) :=
    allF_decode hx fun b r hb => by
      rw [all2_decode (Q := fun _ _ => true) hb hrow fun _ _ _ _ _ _ => rfl]
      simp [width]
  have hhead : (frameLt [] w && decide (readCell (firstFrame (frameAt [] w)) = (0, 0)) &&
      all2 rawNext x w (afterFrame w ++ delimit (bitEncode afterEntry))) =
      gridOk i G := by
    rw [frameLt_decode hw]
    cases G with
    | nil => simp [h₀, gridOk]
    | cons e es =>
      have h0 := frameAt_decode hw (j := []) (by rw [h₀]; simp)
      simp only [h₀, List.getElem_cons_zero] at h0
      have hys := MaximumLeafSpanningTree.decode_shift hw (bitDecode_bitEncode afterEntry)
      rw [all2_decode hw hys fun a b a' b' ha hb => rawNext_eq hx ha hb, readEntry_eq h0, gridOk,
        grid_zip]
      simp [h₀]
  have hentry : allF rawEntry x w = G.all (entryOk i) :=
    allF_decode hw fun b e he => rawEntry_eq hx he
  have hpass : allF rawPass (delimit x ++ w) w = G.all fun e =>
      (!decide (code i e.1 = 1) && !decide (3 ≤ code i e.1)) ||
        G.all fun f => chain (clear i e.1) (before f.1) f.2 :=
    allF_decode hw fun b e he => by
      have hq := (decode_pair_fields (a := e.1) (b := e.2) he).1
      rw [rawPass, firstFrame_delimit, afterFrame_delimit, rawCode_eq hx, readEntry_eq he,
        allF_decode hw fun b' f hf => by
          obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := f.1) (b := f.2) hf
          exact rawChain_eq h₁ h₂ fun a c a' c' ha hc => by
            simp only [rawClear, firstFrame_delimit, afterFrame_delimit, readShot_eq ha,
              readShot_eq hc, readCell_eq hq, rawCode_eq hx]
            rfl]
      rfl
  have hdisj : allF (fun c e => rawChain rawApartAll (delimit c ++ firstFrame e) (firstFrame e)
      (afterFrame e)) w w = G.all fun e =>
        chain (fun r s => G.all fun f => chain (apart e.1 r s f.1) (before f.1) f.2)
          (before e.1) e.2 :=
    allF_decode hw fun b e he => by
      obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := e.1) (b := e.2) he
      exact rawChain_eq h₁ h₂ fun a c a' c' ha hc => by
        rw [rawApartAll, firstFrame_delimit, afterFrame_delimit]
        exact allF_decode hw fun b' f hf => by
          obtain ⟨h₃, h₄⟩ := decode_pair_fields (a := f.1) (b := f.2) hf
          exact rawChain_eq h₃ h₄ fun a₁ c₁ a₁' c₁' ha₁ hc₁ => by
            simp only [rawApart, firstFrame_delimit, afterFrame_delimit, readCell_eq h₁,
              readCell_eq h₃, readShot_eq ha, readShot_eq hc, readShot_eq ha₁, readShot_eq hc₁]
  have hholes : allF rawHole (delimit x ++ w) w = G.all fun e =>
      !decide (code i e.1 = 1) || G.any fun f => f.2.any fun s => decide (s.1 = e.1) :=
    allF_decode hw fun b e he => by
      have hq := (decode_pair_fields (a := e.1) (b := e.2) he).1
      have hin (b' : List Bool) (f : Entry) (hf : bitDecode b' = some f) :
          anyF (fun q' s => decide (readCell (firstFrame s) = readCell q')) (firstFrame b)
            (afterFrame b') = f.2.any fun s => decide (s.1 = e.1) :=
        anyF_decode (decode_pair_fields (a := f.1) (b := f.2) hf).2 fun b'' s hs => by
          rw [readStop_eq hs, readCell_eq hq]
      rw [rawHole, firstFrame_delimit, afterFrame_delimit, rawCode_eq hx, readEntry_eq he,
        anyF_decode hw hin]
  rw [rawTest, hx, hw, Option.isSome_some, Option.isSome_some, Bool.true_and, Bool.true_and,
    frameLt_decode hx, frameLt_decode hrow, hboard, hhead, hentry, hpass, hdisj, hholes, h₀]
  rfl

/-! ### The test on encodings runs in polynomial time -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private theorem polyCellEq {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (readCell (a s) = readCell (b s)) := by
  -- two cells are equal when both coordinates are
  have hx := polyNatEq (ha.comp polyFirstFrame) (hb.comp polyFirstFrame)
  have hy := polyNatEq (ha.comp polyAfterFrame) (hb.comp polyAfterFrame)
  convert (combine Bool.and hx hy) using 1
  funext s
  symm
  rw [← Bool.decide_and]
  exact decide_eq_decide.2 (Prod.ext_iff (x := readCell (a s)) (y := readCell (b s))).symm

private theorem polyLands {c t d a b : List Bool → List Bool} (hc : IsPolyTime c)
    (ht : IsPolyTime t) (hd : IsPolyTime d) (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => lands (decodeNat (c s)) (decodeNat (t s)) (decodeNat (d s))
      (readCell (a s)) (readCell (b s)) := by
  have enc := fun n : ℕ => polyConst (encodeNat n)
  have a₁ := ha.comp polyFirstFrame
  have a₂ := ha.comp polyAfterFrame
  have b₁ := hb.comp polyFirstFrame
  have b₂ := hb.comp polyAfterFrame
  have t₂ := polyEncodeAdd ht (enc 2)
  -- one case per direction: the shot moves along one coordinate and keeps the other
  have right := combine Bool.and (combine Bool.and (polyNatEq hd (enc 0))
    (polyNatEq (polyEncodeAdd a₁ hc) (polyEncodeAdd b₁ t₂))) (polyNatEq a₂ b₂)
  have left := combine Bool.and (combine Bool.and (polyNatEq hd (enc 1))
    (polyNatEq (polyEncodeAdd b₁ hc) (polyEncodeAdd a₁ t₂))) (polyNatEq a₂ b₂)
  have down := combine Bool.and (combine Bool.and (polyNatEq hd (enc 2))
    (polyNatEq (polyEncodeAdd a₂ hc) (polyEncodeAdd b₂ t₂))) (polyNatEq a₁ b₁)
  have up := combine Bool.and (combine Bool.and (polyNatEq hd (enc 3))
    (polyNatEq (polyEncodeAdd b₂ hc) (polyEncodeAdd a₂ t₂))) (polyNatEq a₁ b₁)
  convert combine Bool.and (polyNatLt t₂ hc)
    (combine Bool.or (combine Bool.or (combine Bool.or right left) down) up) using 1
  funext s
  symm
  simp only [lands, readCell, Function.comp_apply, decode_encodeNat]
  rfl

section Boxes

variable {d a b : List Bool → List Bool} (hd : IsPolyTime d) (ha : IsPolyTime a)
  (hb : IsPolyTime b)

include hd ha hb

private theorem polyLo₁ : IsPolyTime fun s =>
    encodeNat (lo (decodeNat (d s)) (readCell (a s)) (readCell (b s))).1 := by
  have enc := fun n : ℕ => polyConst (encodeNat n)
  convert (polyIte (polyNatEq hd (enc 0)) (polyEncodeAdd (ha.comp polyFirstFrame) (enc 1))
    (polyIte (polyNatEq hd (enc 1)) (polyEncodeAdd (hb.comp polyFirstFrame) (enc 0))
      (polyEncodeAdd (ha.comp polyFirstFrame) (enc 0)))) using 1
  funext s
  symm
  simp only [lo, readCell, Function.comp_apply, decode_encodeNat, Nat.add_zero, decide_eq_true_eq]
  split_ifs <;> rfl

private theorem polyLo₂ : IsPolyTime fun s =>
    encodeNat (lo (decodeNat (d s)) (readCell (a s)) (readCell (b s))).2 := by
  have enc := fun n : ℕ => polyConst (encodeNat n)
  convert (polyIte (polyNatEq hd (enc 0)) (polyEncodeAdd (ha.comp polyAfterFrame) (enc 0))
    (polyIte (polyNatEq hd (enc 1)) (polyEncodeAdd (ha.comp polyAfterFrame) (enc 0))
      (polyIte (polyNatEq hd (enc 2)) (polyEncodeAdd (ha.comp polyAfterFrame) (enc 1))
        (polyEncodeAdd (hb.comp polyAfterFrame) (enc 0))))) using 1
  funext s
  symm
  simp only [lo, readCell, Function.comp_apply, decode_encodeNat, Nat.add_zero, decide_eq_true_eq]
  split_ifs <;> rfl

private theorem polyHi₁ : IsPolyTime fun s =>
    encodeNat (hi (decodeNat (d s)) (readCell (a s)) (readCell (b s))).1 := by
  have enc := fun n : ℕ => polyConst (encodeNat n)
  convert (polyIte (polyNatEq hd (enc 0)) (polyEncodeAdd (hb.comp polyFirstFrame) (enc 1))
    (polyIte (polyNatEq hd (enc 1)) (polyEncodeAdd (ha.comp polyFirstFrame) (enc 0))
      (polyEncodeAdd (ha.comp polyFirstFrame) (enc 1)))) using 1
  funext s
  symm
  simp only [hi, readCell, Function.comp_apply, decode_encodeNat, Nat.add_zero, decide_eq_true_eq]
  split_ifs <;> rfl

private theorem polyHi₂ : IsPolyTime fun s =>
    encodeNat (hi (decodeNat (d s)) (readCell (a s)) (readCell (b s))).2 := by
  have enc := fun n : ℕ => polyConst (encodeNat n)
  convert (polyIte (polyNatEq hd (enc 0)) (polyEncodeAdd (ha.comp polyAfterFrame) (enc 1))
    (polyIte (polyNatEq hd (enc 1)) (polyEncodeAdd (ha.comp polyAfterFrame) (enc 1))
      (polyIte (polyNatEq hd (enc 2)) (polyEncodeAdd (hb.comp polyAfterFrame) (enc 1))
        (polyEncodeAdd (ha.comp polyAfterFrame) (enc 0))))) using 1
  funext s
  symm
  simp only [hi, readCell, Function.comp_apply, decode_encodeNat, Nat.add_zero, decide_eq_true_eq]
  split_ifs <;> rfl

end Boxes

private theorem polyInBox {q d a b : List Bool → List Bool} (hq : IsPolyTime q) (hd : IsPolyTime d)
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => inBox (readCell (q s))
      (lo (decodeNat (d s)) (readCell (a s)) (readCell (b s)))
      (hi (decodeNat (d s)) (readCell (a s)) (readCell (b s))) := by
  have q₁ := hq.comp polyFirstFrame
  have q₂ := hq.comp polyAfterFrame
  convert (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNotB (polyNatLt q₁ (polyLo₁ hd ha hb))) (polyNatLt q₁ (polyHi₁ hd ha hb)))
    (polyNotB (polyNatLt q₂ (polyLo₂ hd ha hb)))) (polyNatLt q₂ (polyHi₂ hd ha hb))) using 1
  funext s
  symm
  have key (x y : ℕ) : (!decide (x < y)) = decide (y ≤ x) := by
    by_cases h : x < y
    · simp only [h, decide_true, Bool.not_true]
      exact (decide_eq_false (by omega)).symm
    · simp only [h, decide_false, Bool.not_false]
      exact (decide_eq_true (by omega)).symm
  simp only [inBox, readCell, Function.comp_apply, decode_encodeNat, key]
  rfl

private theorem polyMeets {d a b d' a' b' : List Bool → List Bool} (hd : IsPolyTime d)
    (ha : IsPolyTime a) (hb : IsPolyTime b) (hd' : IsPolyTime d') (ha' : IsPolyTime a')
    (hb' : IsPolyTime b') :
    IsPolyTime fun s => meets (lo (decodeNat (d s)) (readCell (a s)) (readCell (b s)))
      (hi (decodeNat (d s)) (readCell (a s)) (readCell (b s)))
      (lo (decodeNat (d' s)) (readCell (a' s)) (readCell (b' s)))
      (hi (decodeNat (d' s)) (readCell (a' s)) (readCell (b' s))) := by
  convert (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatLt (polyLo₁ hd ha hb) (polyHi₁ hd' ha' hb'))
    (polyNatLt (polyLo₁ hd' ha' hb') (polyHi₁ hd ha hb)))
    (polyNatLt (polyLo₂ hd ha hb) (polyHi₂ hd' ha' hb')))
    (polyNatLt (polyLo₂ hd' ha' hb') (polyHi₂ hd ha hb))) using 1
  funext s
  symm
  simp only [meets, decode_encodeNat]

private theorem polyRawFlies :
    IsPolyTime fun s => rawFlies (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have enc := fun n : ℕ => polyConst (encodeNat n)
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  have X := fst.comp fst
  have cw := fst.comp snd
  have R := snd.comp fst
  have S := snd.comp snd
  have dR := (R.comp snd).comp snd
  have tR := (R.comp snd).comp fst
  have dS := (S.comp snd).comp snd
  have tS := (S.comp snd).comp fst
  have stopR := R.comp fst
  have stopS := S.comp fst
  -- the codes of the two stops, read from the board
  have codeR := polyFrameAt (stopR.comp fst) (polyFrameAt (stopR.comp snd) X)
  have codeS := polyFrameAt (stopS.comp fst) (polyFrameAt (stopS.comp snd) X)
  have onS := combine Bool.and (polyFrameLt (stopS.comp fst) (polyFrameAt (polyConst []) X))
    (polyFrameLt (stopS.comp snd) X)
  convert (combine Bool.and (polyNotB (polyNatEq dR (enc 4)))
    (polyIteB (polyNatEq dS (enc 4))
      (combine Bool.and (polyNotB (polyNatEq dR (enc 5))) (polyNatEq codeR (enc 1)))
      (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
        (polyIteB (polyNatEq dR (enc 5)) (polyNatEq tS (enc 0))
          (polyNatEq tS (polyEncodeAdd tR (enc 1))))
        (polyLands cw tS dS stopR stopS)) onS)
        (polyNotB (polyNatEq codeS (enc 2))))
        (combine Bool.or (polyNatEq dR (enc 5)) (polyNotB (polyNatEq codeR (enc 1))))))) using 1
  funext s
  symm
  simp only [rawFlies, readShot, readCell, rawCode, Function.comp_apply, decode_encodeNat,
    decide_eq_true_eq]
  by_cases h₁ : decodeNat (afterFrame (afterFrame (firstFrame (afterFrame s)))) = 5
  · simp only [h₁, ite_true]
    rfl
  · simp only [h₁, ite_false]
    rfl

private theorem polyRawChain {P : List Bool → List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)))
    {c p ss : List Bool → List Bool} (hc : IsPolyTime c) (hp : IsPolyTime p)
    (hss : IsPolyTime ss) : IsPolyTime fun s => rawChain P (c s) (p s) (ss s) :=
  polyAll2 hP hc (StreamScan.polyAppend
      ((StreamScan.polyAppend (hp.comp StreamScan.polyDelimit) (polyConst _)).comp
        StreamScan.polyDelimit) hss)
    (StreamScan.polyAppend hss (polyConst _))

private theorem polyRawNext :
    IsPolyTime fun s => rawNext (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have enc := fun n : ℕ => polyConst (encodeNat n)
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  have X := fst
  have E := snd.comp fst
  have N := snd.comp snd
  have ex := (E.comp fst).comp fst
  have ey := (E.comp fst).comp snd
  have nx := (N.comp fst).comp fst
  have ny := (N.comp fst).comp snd
  have row := polyFrameAt (polyConst []) X
  have onE := combine Bool.and
    (polyFrameLt ((E.comp fst).comp fst) (polyFrameAt (polyConst []) X))
    (polyFrameLt ((E.comp fst).comp snd) X)
  convert (combine Bool.and onE
    (polyIteB (combine Bool.and (polyFrameLt (polyConst []) (N.comp snd))
        (polyNatEq ((polyFrameAt (polyConst []) (N.comp snd)).comp snd |>.comp snd) (enc 4)))
      (combine Bool.and (polyNotB (polyFrameLt (polyEncodeAdd ex (enc 1)) row))
        (polyNotB (polyFrameLt (polyEncodeAdd ey (enc 1)) X)))
      (polyIteB (polyFrameLt (polyEncodeAdd ex (enc 1)) row)
        (combine Bool.and (polyNatEq nx (polyEncodeAdd ex (enc 1))) (polyNatEq ny ey))
        (combine Bool.and (polyNatEq nx (enc 0))
          (polyNatEq ny (polyEncodeAdd ey (enc 1))))))) using 1
  funext s
  symm
  simp only [rawNext, rawEnd, readCell, Function.comp_apply, decode_encodeNat]
  rfl

private theorem polyRawEntry : IsPolyTime fun s => rawEntry (firstFrame s) (afterFrame s) := by
  have enc := fun n : ℕ => polyConst (encodeNat n)
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  have code := polyFrameAt ((snd.comp fst).comp fst) (polyFrameAt ((snd.comp fst).comp snd) fst)
  convert (polyIteB (polyNotB (polyNatLt code (enc 3)))
    (polyRawChain polyRawFlies (StreamScan.polyAppend (fst.comp StreamScan.polyDelimit) code)
      (snd.comp fst) (snd.comp snd))
    (polyNotB (polyFrameLt (polyConst []) (snd.comp snd)))) using 1
  funext s
  symm
  simp only [rawEntry, rawCode, Function.comp_apply, decode_encodeNat]
  by_cases h : 3 ≤ decodeNat (frameAt (firstFrame (firstFrame (afterFrame s)))
    (frameAt (afterFrame (firstFrame (afterFrame s))) (firstFrame s)))
  · simp only [h, ite_true, show ¬ decodeNat (frameAt (firstFrame (firstFrame (afterFrame s)))
      (frameAt (afterFrame (firstFrame (afterFrame s))) (firstFrame s))) < 3 by omega,
      decide_false, Bool.not_false]
  · simp only [h, ite_false, show decodeNat (frameAt (firstFrame (firstFrame (afterFrame s)))
      (frameAt (afterFrame (firstFrame (afterFrame s))) (firstFrame s))) < 3 by omega,
      decide_true, Bool.not_true]
    rfl

private theorem polyRawClear :
    IsPolyTime fun s => rawClear (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have enc := fun n : ℕ => polyConst (encodeNat n)
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  have q := fst.comp snd
  have R := snd.comp fst
  have S := snd.comp snd
  have dS := (S.comp snd).comp snd
  convert (combine Bool.or (combine Bool.or (polyNatEq dS (enc 4))
    (polyNotB (polyInBox q dS (R.comp fst) (S.comp fst))))
    (combine Bool.and
      (polyNatEq (polyFrameAt (q.comp fst) (polyFrameAt (q.comp snd) (fst.comp fst))) (enc 1))
      (polyCellEq (S.comp fst) q))) using 1
  funext s
  symm
  simp only [rawClear, readShot, rawCode, Function.comp_apply]
  rfl

private theorem polyRawPass : IsPolyTime fun s => rawPass (firstFrame s) (afterFrame s) := by
  have enc := fun n : ℕ => polyConst (encodeNat n)
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  have X := fst.comp fst
  have code := polyFrameAt ((snd.comp fst).comp fst) (polyFrameAt ((snd.comp fst).comp snd) X)
  have chain := polyRawChain polyRawClear fst (snd.comp fst) (snd.comp snd)
  convert (combine Bool.or (combine Bool.and (polyNotB (polyNatEq code (enc 1)))
      (polyNotB (polyNotB (polyNatLt code (enc 3)))))
    (polyAllF (P := fun c f => rawChain rawClear c (firstFrame f) (afterFrame f))
      chain
      (StreamScan.polyAppend (X.comp StreamScan.polyDelimit) (snd.comp fst))
      (fst.comp snd))) using 1
  funext s
  symm
  simp only [rawPass, rawCode, Function.comp_apply, decode_encodeNat, Bool.not_not]
  congr 2
  by_cases h : 3 ≤ decodeNat (frameAt (firstFrame (firstFrame (afterFrame s)))
    (frameAt (afterFrame (firstFrame (afterFrame s))) (firstFrame (firstFrame s))))
  · simp only [h, decide_true]
    exact decide_eq_false (by omega)
  · simp only [h, decide_false]
    exact decide_eq_true (by omega)

private theorem polyRawApart :
    IsPolyTime fun s => rawApart (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have enc := fun n : ℕ => polyConst (encodeNat n)
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  have C₁ := fst.comp fst
  have pe := C₁.comp fst
  have rr := (C₁.comp snd).comp fst
  have ss := (C₁.comp snd).comp snd
  have pf := fst.comp snd
  have R := snd.comp fst
  have S := snd.comp snd
  convert (combine Bool.or (combine Bool.or (combine Bool.or
    (polyNatEq ((ss.comp snd).comp snd) (enc 4)) (polyNatEq ((S.comp snd).comp snd) (enc 4)))
    (combine Bool.and (polyCellEq pe pf)
      (polyNatEq ((ss.comp snd).comp fst) ((S.comp snd).comp fst))))
    (polyNotB (polyMeets ((ss.comp snd).comp snd) (rr.comp fst) (ss.comp fst)
      ((S.comp snd).comp snd) (R.comp fst) (S.comp fst)))) using 1
  funext s
  symm
  simp only [rawApart, apart, readShot, Function.comp_apply]
  rfl

private theorem polyRawApartAll :
    IsPolyTime fun s => rawApartAll (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  have hP := polyRawChain polyRawApart
    (StreamScan.polyAppend (fst.comp StreamScan.polyDelimit) (snd.comp fst)) (snd.comp fst)
    (snd.comp snd)
  have hc := StreamScan.polyAppend ((fst.comp snd).comp StreamScan.polyDelimit)
    (StreamScan.polyAppend ((snd.comp fst).comp StreamScan.polyDelimit) (snd.comp snd))
  exact (polyAllF
    (P := fun c f => rawChain rawApart (delimit c ++ firstFrame f) (firstFrame f) (afterFrame f))
    hP hc (fst.comp fst))

private theorem polyRawHole : IsPolyTime fun s => rawHole (firstFrame s) (afterFrame s) := by
  have enc := fun n : ℕ => polyConst (encodeNat n)
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  have code := polyFrameAt ((snd.comp fst).comp fst)
    (polyFrameAt ((snd.comp fst).comp snd) (fst.comp fst))
  have inner := polyAnyF (P := fun q' s => decide (readCell (firstFrame s) = readCell q'))
    (polyCellEq (snd.comp fst) fst) fst (snd.comp snd)
  exact (combine Bool.or (polyNotB (polyNatEq code (enc 1)))
    (polyAnyF (P := fun q f => anyF (fun q' s => decide (readCell (firstFrame s) = readCell q')) q
        (afterFrame f)) inner (snd.comp fst) (fst.comp snd)))

private theorem polyRawTest {x w : List Bool → List Bool} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => rawTest (x s) (w s) := by
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  have nat := polyDecodable_nat
  have cell := polyDecodable_prod nat nat
  have hInst : PolyDecodable Inst := polyDecodable_list (polyDecodable_list nat)
  have hEntries : PolyDecodable (List Entry) :=
    polyDecodable_list (polyDecodable_prod cell (polyDecodable_list (polyDecodable_prod cell cell)))
  have htrue : IsPolyTime fun _ : List Bool => true := by
    convert polyNatEq (polyConst []) (polyConst []) using 1
    funext s
    simp
  have rect := polyAll2 (P := fun _ _ _ => true) htrue (polyConst []) snd fst
  have row := polyFrameAt (polyConst []) hx
  have origin : IsPolyTime fun s =>
      decide (readCell (firstFrame (frameAt [] (w s))) = (0, 0)) := by
    convert polyCellEq ((polyFrameAt (polyConst []) hw).comp fst)
      (polyConst (bitEncode ((0, 0) : ℕ × ℕ))) using 1
    funext s
    simp only [Function.comp_apply, readCell_eq (bitDecode_bitEncode ((0, 0) : ℕ × ℕ))]
  have hxw := StreamScan.polyAppend (hx.comp StreamScan.polyDelimit) hw
  have hdisj := polyAllF
    (P := fun c e => rawChain rawApartAll (delimit c ++ firstFrame e) (firstFrame e) (afterFrame e))
    ((polyRawChain polyRawApartAll
      (StreamScan.polyAppend (fst.comp StreamScan.polyDelimit) (snd.comp fst)) (snd.comp fst)
      (snd.comp snd))) hw hw
  exact (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (combine Bool.and (hInst _ hx) (hEntries _ hw))
        (polyFrameLt (polyConst []) hx)) (polyFrameLt (polyConst []) row))
      (polyAllF (P := fun r₀ r => all2 (fun _ _ _ => true) [] r r₀) rect row hx))
      (combine Bool.and (combine Bool.and (polyFrameLt (polyConst []) hw) origin)
        (polyAll2 polyRawNext hx hw (StreamScan.polyAppend (hw.comp snd) (polyConst _)))))
      (polyAllF polyRawEntry hx hw))
      (polyAllF polyRawPass hxw hw)) hdisj)
      (polyAllF polyRawHole hxw hw))

/-- The verifier on a pair of bit strings. -/
private def verifier (q : List Bool × List Bool) : Bool := rawTest q.1 q.2

/-! ### The size of the certificate -/

private theorem width_le {x : List Bool} {i : Inst} (hx : bitDecode x = some i) :
    width i ≤ x.length := by
  have h₀ : decodeNat [] = 0 := rfl
  have h₁ := decoded_list_length_le (row0_decode hx)
  refine h₁.trans ?_
  have hb : ∃ bs, undelimitBlocks x = some bs := by
    change (undelimitBlocks x).bind (List.mapM bitDecode) = some i at hx
    obtain ⟨bs, hb, -⟩ := Option.bind_eq_some_iff.mp hx
    exact ⟨bs, hb⟩
  obtain ⟨bs, hb⟩ := hb
  have hx' := blocks_decode_sound hb
  simp only [frameAt, hb]
  cases bs with
  | nil => simp
  | cons b bs =>
    rw [hx']
    simp only [h₀, List.getD_cons_zero, List.map_cons, List.flatten_cons,
      List.length_append, length_delimit]
    omega

/-- A ball's shots number at most the cells they cover. -/
private theorem length_le_path : ∀ (p : ℤ × ℤ) (ℓ : ℕ) (ds : List (Fin 4)), ds.length ≤ ℓ →
    ds.length ≤ (path p ℓ ds).length
  | _, _, [], _ => Nat.zero_le _
  | p, ℓ, d :: ds, h => by
    simp only [List.length_cons] at h
    have := length_le_path (step p ℓ d) (ℓ - 1) ds (by omega)
    simp only [path, List.length_append, List.length_cons, shot, List.length_map,
      List.bind_eq_flatMap, List.pure_def]
    rw [show List.flatMap (fun a : ℕ => [(a : ℤ)]) (List.range ℓ) = (List.range ℓ).map Nat.cast from
      List.flatMap_pure_eq_map _ _, List.length_map, List.length_range]
    omega

/-- The shots `records p ℓ t ds` are numbered below `t + |ds|`, have directions below `4`, and
stop at the stops of `ds`. -/
private theorem mem_records : ∀ (p : ℤ × ℤ) (ℓ t : ℕ) (ds : List (Fin 4)), ∀ s ∈ records p ℓ t ds,
    s.2.1 < t + ds.length ∧ s.2.2 < 4 ∧ ∃ q ∈ stops p ℓ ds, s.1 = (q.1.toNat, q.2.toNat)
  | _, _, _, [], s, hs => by simp [records] at hs
  | p, ℓ, t, d :: ds, s, hs => by
    rw [records, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact ⟨by simp, d.isLt, _, List.mem_cons_self, rfl⟩
    · obtain ⟨h₁, h₂, q, hq, h₃⟩ := mem_records _ _ _ ds s hs
      have hq' : q ∈ stops p ℓ (d :: ds) := by
        rw [stops]
        exact List.mem_cons_of_mem _ hq
      exact ⟨by simp only [List.length_cons]; omega, h₂, q, hq', h₃⟩

private theorem stops_sub_path : ∀ (p : ℤ × ℤ) (ℓ : ℕ) (ds : List (Fin 4)), ds.length ≤ ℓ →
    ∀ q ∈ stops p ℓ ds, q ∈ path p ℓ ds
  | _, _, [], _, q, hq => by simp [stops] at hq
  | p, ℓ, d :: ds, h, q, hq => by
    simp only [List.length_cons] at h
    rw [stops, List.mem_cons] at hq
    rcases hq with rfl | hq
    · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
      simp [path, shot, step, List.range_succ]
    · rw [path]
      exact List.mem_append_right _ (stops_sub_path _ _ ds (by omega) q hq)


private theorem length_records : ∀ (p : ℤ × ℤ) (ℓ t : ℕ) (ds : List (Fin 4)),
    (records p ℓ t ds).length = ds.length
  | _, _, _, [] => rfl
  | p, ℓ, t, d :: ds => by rw [records, List.length_cons, length_records, List.length_cons]

/-- The certificate of a solution has polynomial size. -/
private theorem encode_cert_le {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    {plan : ℕ × ℕ → List (Fin 4)} (hlegal : ∀ c ∈ balls i, LegalShots i c (plan c))
    (hnd : ((balls i).flatMap fun c => cell c :: path (cell c) (code i c - 2) (plan c)).Nodup) :
    (bitEncode (certOf i plan)).length ≤ x.length * x.length *
      (2 * (6 * (x.length * x.length + x.length + 4) + 3 + x.length * x.length *
        (18 * (x.length * x.length + x.length + 4) + 9)) + 1) := by
  have hh : i.length ≤ x.length := decoded_list_length_le hx
  have hw : width i ≤ x.length := width_le hx
  generalize x.length = N at hh hw ⊢
  obtain ⟨M, hM⟩ : ∃ M, M = N * N + N + 4 := ⟨_, rfl⟩
  rw [← hM]
  -- a pair of numbers at most `M` has an encoding of length at most `3 * M + 1`
  have encode_pair_le {a b : ℕ} (ha : a ≤ M) (hb : b ≤ M) :
      (bitEncode (a, b)).length ≤ 3 * M + 1 := by
    have sa : a.size ≤ a := Nat.size_le.2 Nat.lt_two_pow_self
    have sb : b.size ≤ b := Nat.size_le.2 Nat.lt_two_pow_self
    rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl, List.length_append,
      length_delimit, BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.bitEncode_nat,
      BinaryNatEncoding.length_encodeNat, BinaryNatEncoding.length_encodeNat]
    omega
  have hcells : (cells i).length ≤ N * N := by
    rw [cells_eq, List.length_map, List.length_range]
    exact Nat.mul_le_mul hh hw
  have hnd' := List.nodup_flatMap.1 hnd
  -- the shots of a ball number at most the cells of the board
  have hplan {c : ℕ × ℕ} (hc : c ∈ balls i) : (plan c).length ≤ N * N := by
    have hp := (List.nodup_cons.1 (hnd'.1 c hc)).2
    have hsub : path (cell c) (code i c - 2) (plan c) ⊆ (cells i).map cell := fun q hq => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := (hlegal c hc).2.2.1 q hq
      exact List.mem_map.2 ⟨(q.1.toNat, q.2.toNat), mem_cells.2 (onBoard_toNat ⟨h₁, h₂, h₃, h₄⟩),
        by simp only [cell, Int.toNat_of_nonneg h₁, Int.toNat_of_nonneg h₃]⟩
    have h₁ := hp.length_le_of_subset hsub
    rw [List.length_map] at h₁
    exact (length_le_path _ _ _ (hlegal c hc).2.1).trans (h₁.trans hcells)
  refine (MinimumEquivalentDigraph.length_encode_list_le _
    (6 * M + 3 + N * N * (18 * M + 9)) fun e he => ?_).trans
    (Nat.mul_le_mul (by rw [certOf, List.length_map]; exact hcells) le_rfl)
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
  have hcb := mem_cells.1 hc
  simp only [onBoard, Bool.and_eq_true, decide_eq_true_eq] at hcb
  have hcell : (bitEncode c).length ≤ 3 * M + 1 := encode_pair_le (by omega) (by omega)
  have hshots : (bitEncode (shotsOf i plan c)).length ≤ N * N * (18 * M + 9) := by
    unfold shotsOf
    split_ifs with h3
    · have hcb' : c ∈ balls i := mem_balls.2 ⟨mem_cells.1 hc, h3⟩
      refine (MinimumEquivalentDigraph.length_encode_list_le _ (9 * M + 4) fun s hs => ?_).trans
        (Nat.mul_le_mul (by rw [length_records]; exact hplan hcb') (by omega))
      obtain ⟨ht, hd, q, hq, hsq⟩ := mem_records _ _ _ _ s hs
      obtain ⟨⟨sx, sy⟩, st, sd⟩ := s
      simp only [Prod.mk.injEq] at hsq
      dsimp only at ht hd
      have hqg := (hlegal c hcb').2.2.1 q
        (stops_sub_path _ _ _ (hlegal c hcb').2.1 q hq)
      obtain ⟨g₁, g₂, g₃, g₄⟩ := hqg
      have hpl := hplan hcb'
      have e₁ : (bitEncode (sx, sy)).length ≤ 3 * M + 1 := encode_pair_le (by omega) (by omega)
      have e₂ : (bitEncode (st, sd)).length ≤ 3 * M + 1 := encode_pair_le (by omega) (by omega)
      change (delimit (bitEncode (sx, sy)) ++ bitEncode (st, sd)).length ≤ _
      simp only [List.length_append, length_delimit]
      omega
    · exact Nat.zero_le _
  change (delimit (bitEncode c) ++ bitEncode (shotsOf i plan c)).length ≤ _
  simp only [List.length_append, length_delimit]
  omega

/-! ### Membership in NP -/

/-- **HERUGOLF belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem herugolf_mem_NP :
    herugolfDec ∈ Cslib.Complexity.NP := by
  -- The certificate lists the cells of the board in row-major order, each with the shots of the
  -- ball on it (none for any other cell); a shot gives the cell where it stops, its number among
  -- the shots of its ball and its direction. The cells a shot covers form a box between its start
  -- and its stop, so an arrow passes over a cell when the cell lies in its box, and two arrows
  -- overlap when their boxes meet: the verifier only adds and compares coordinates, and never
  -- writes a ball's number in unary.
  -- On the encoding of a pair, the verifier reads the board and the certificate back.
  have hV : IsPolyTime verifier := by
    have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    refine polyFromRaw (polyRawTest (polyFirstFrame.comp unframe) (polyAfterFrame.comp unframe))
      fun ⟨x, w⟩ => ?_
    change rawTest (StreamScan.unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)))
      (StreamScan.unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = rawTest x w
    rw [firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
      StreamScan.unframeBits_encode]
  refine ⟨Polynomial.C 400 * (Polynomial.X + 1) ^ 6, verifier, hV, fun x => ?_⟩
  cases hx : bitDecode (α := HerugolfInstance) x with
  | none => simp [herugolfDec, hx, verifier, rawTest]
  | some i =>
    simp only [herugolfDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, plan, hlegal, hnd, hholes⟩
      refine ⟨bitEncode (certOf i plan), ?_, ?_⟩
      · have h := encode_cert_le hx hlegal hnd
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        have : x.length * x.length * (2 * (6 * (x.length * x.length + x.length + 4) + 3 +
            x.length * x.length * (18 * (x.length * x.length + x.length + 4) + 9)) + 1) ≤
            400 * (x.length + 1) ^ 6 := by
          nlinarith [Nat.zero_le x.length, Nat.zero_le (x.length * x.length),
            Nat.zero_le (x.length * x.length * x.length)]
        exact_mod_cast h.trans this
      · change rawTest x (bitEncode (certOf i plan)) = true
        rw [rawTest_eq hx (bitDecode_bitEncode _)]
        exact test_of_feasible hw hlegal hnd hholes
    · rintro ⟨w, -, hv⟩
      change rawTest x w = true at hv
      cases hG : bitDecode (α := List Entry) w with
      | none => simp [rawTest, hG] at hv
      | some G =>
        rw [rawTest_eq hx hG] at hv
        exact feasible_of_test hv

end MetaMathlibExt.Complexity.NPComplete.Herugolf
