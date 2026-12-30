/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RubiksSquareDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.List

/-!
# RUBIK'S SQUARE belongs to NP

A certificate for an instance with side length `n` and move budget `k` holds two lists of flips and
six colours. The flips of the first list, applied in order, turn the configuration of the instance
into one of the placements `solvedPlacements n`. The second list has at most `k` flips, which turn
the configuration into the solved puzzle with the six colours; these are pairwise different. A flip
is a pair of a Boolean (`false` for a row, `true` for a column) and an index below `n`.

* `exists_short_run`: every sequence of flips has the effect of one that is no longer and has at
  most `4096 n² + 2 n` flips.
* `check_sound`, `check_complete`: a passing certificate gives a well-formed, feasible instance,
  and every such instance has a passing certificate of at most
  `4 (4096 n² + 2 n) (2 n + 7) + 40` bits.
* `verify`, `polyVerify`: the verifier on bit strings, and its polynomial running time.
* `rubiksSquare_mem_NP`: RUBIK'S SQUARE belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RubiksSquare

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### Flips as parity bits -/

section Track

variable {n : ℕ}

/-- A move: `Sum.inl` for a row, `Sum.inr` for a column. -/
private abbrev Move (n : ℕ) := Fin n ⊕ Fin n

/-- `x`, or its mirror image `n - 1 - x` when `r` holds. -/
private def mirror (x : Fin n) (r : Bool) : Fin n := if r then x.rev else x

/-- One flip on a cubie that started at `(x, y)`. The state `(r, c)` holds the parities of the
numbers of row flips and of column flips that have moved the cubie; it then sits at
`(mirror x r, mirror y c)`. -/
private def step (x y : Fin n) : Move n → Bool × Bool → Bool × Bool
  | .inl j, s => if j = mirror y s.2 then (!s.1, s.2) else s
  | .inr j, s => if j = mirror x s.1 then (s.1, !s.2) else s

/-- The state of a cubie that started at `(x, y)` after the flips `w`, applied from the last one to
the first, from the state `s`. -/
private def run (w : List (Move n)) (x y : Fin n) (s : Bool × Bool) : Bool × Bool :=
  w.foldr (step x y) s

/-- The configuration whose cubie at `(x, y)` is that of `C` at `(mirror x r, mirror y c)`, turned
over by `r` row flips and `c` column flips, where `(r, c) = s x y`. -/
private def act [NeZero n] (s : Fin n → Fin n → Bool × Bool) (C : Config n) : Config n where
  top x y := if (s x y).1 = (s x y).2 then C.top (mirror x (s x y).1) (mirror y (s x y).2)
    else C.bottom (mirror x (s x y).1) (mirror y (s x y).2)
  bottom x y := if (s x y).1 = (s x y).2 then C.bottom (mirror x (s x y).1) (mirror y (s x y).2)
    else C.top (mirror x (s x y).1) (mirror y (s x y).2)
  east y := if (s (Fin.rev 0) y).1 then C.west (mirror y (s (Fin.rev 0) y).2)
    else C.east (mirror y (s (Fin.rev 0) y).2)
  west y := if (s 0 y).1 then C.east (mirror y (s 0 y).2) else C.west (mirror y (s 0 y).2)
  north x := if (s x (Fin.rev 0)).2 then C.south (mirror x (s x (Fin.rev 0)).1)
    else C.north (mirror x (s x (Fin.rev 0)).1)
  south x := if (s x 0).2 then C.north (mirror x (s x 0).1) else C.south (mirror x (s x 0).1)

private theorem act_applyMove [NeZero n] (s : Fin n → Fin n → Bool × Bool) (m : Move n)
    (C : Config n) : act s (applyMove m C) = act (fun x y => step x y m (s x y)) C := by
  have h0 (j : Fin n) : (j : ℕ) = 0 ↔ j = 0 := Fin.val_eq_zero_iff
  have hl (j : Fin n) : (j : ℕ) + 1 = n ↔ j = Fin.rev 0 := by
    rw [Fin.ext_iff, Fin.val_rev, Fin.val_zero]
    omega
  rcases m with j | j <;>
  · simp only [act, applyMove, flipRow, flipColumn, Config.mk.injEq, h0, hl, funext_iff]
    refine ⟨fun x y => ?_, fun x y => ?_, fun y => ?_, fun y => ?_, fun x => ?_, fun x => ?_⟩ <;>
      grind [step, mirror]

/-- The states that `run` gives to the cubies determine the effect of a sequence of flips. -/
private theorem foldl_eq_act [NeZero n] (w : List (Move n)) (C : Config n) :
    w.foldl (fun C m => applyMove m C) C = act (fun x y => run w x y (false, false)) C := by
  induction w generalizing C with
  | nil => simp [run, act, mirror]
  | cons m w ih => rw [List.foldl_cons, ih, act_applyMove]; rfl

private theorem run_append (u v : List (Move n)) (x y : Fin n) (s : Bool × Bool) :
    run (u ++ v) x y s = run u x y (run v x y s) := List.foldr_append

private theorem step_step (x y : Fin n) (m : Move n) (s : Bool × Bool) :
    step x y m (step x y m s) = s := by
  rcases m with j | j <;> simp only [step] <;> split_ifs <;> simp_all

private theorem run_reverse (w : List (Move n)) (x y : Fin n) (s : Bool × Bool) :
    run w.reverse x y (run w x y s) = s := by
  induction w with
  | nil => rfl
  | cons m w ih =>
    rw [List.reverse_cons, run_append]
    change run w.reverse x y (step x y m (step x y m (run w x y s))) = s
    rw [step_step, ih]

/-! ### Short sequences of flips -/

/-- The smaller of `x` and its mirror image. -/
private def low (x : Fin n) : Fin n := min x x.rev

/-- The block of the position `(x, y)`; the positions of a block are the mirror images of one. -/
private def block (x y : Fin n) : Fin n × Fin n := (low x, low y)

/-- The flip `m` moves cubies of the block `b`. -/
private def near (b : Fin n × Fin n) : Move n → Bool
  | .inl j => low j = b.2
  | .inr j => low j = b.1

private theorem near_inl {b : Fin n × Fin n} {j : Fin n} : near b (.inl j) ↔ low j = b.2 := by
  simp [near]

private theorem near_inr {b : Fin n × Fin n} {j : Fin n} : near b (.inr j) ↔ low j = b.1 := by
  simp [near]

private theorem low_mirror (x : Fin n) (r : Bool) : low (mirror x r) = low x := by
  cases r <;> simp [mirror, low, min_comm]

private theorem exists_mirror (x : Fin n) : ∃ r, x = mirror (low x) r := by
  rcases min_choice x x.rev with h | h
  · exact ⟨false, by simp [mirror, low, h]⟩
  · exact ⟨true, by simp [mirror, low, h]⟩

private theorem step_of_not_near {x y : Fin n} {m : Move n} (h : ¬near (block x y) m)
    (s : Bool × Bool) : step x y m s = s := by
  rcases m with j | j
  · refine ite_eq_right ?_
    rintro rfl
    exact h (near_inl.2 (low_mirror _ _))
  · refine ite_eq_right ?_
    rintro rfl
    exact h (near_inr.2 (low_mirror _ _))

private theorem run_filter (w : List (Move n)) (x y : Fin n) (s : Bool × Bool) :
    run (w.filter (near (block x y))) x y s = run w x y s := by
  induction w with
  | nil => rfl
  | cons m w ih =>
    change _ = step x y m (run w x y s)
    by_cases h : near (block x y) m
    · rw [List.filter_cons_of_pos h, ← ih]
      rfl
    · rw [List.filter_cons_of_neg h, ih, step_of_not_near h]

/-- Row flips only change the first parity. -/
private theorem run_rows {w : List (Move n)} (hw : ∀ m ∈ w, m.isLeft) (x y : Fin n)
    (s : Bool × Bool) :
    run w x y s = (s.1 ^^ decide (Odd (w.count (.inl (mirror y s.2)))), s.2) := by
  induction w with
  | nil => simp [run]
  | cons m w ih =>
    change step x y m (run w x y s) = _
    rw [ih fun m hm => hw m (List.mem_cons_of_mem _ hm)]
    rcases m with j | j
    · simp only [step, List.count_cons]
      by_cases h : j = mirror y s.2 <;> simp [h, Nat.odd_add_one, -Nat.not_odd_iff_even]
    · simpa using hw _ List.mem_cons_self

/-- Column flips only change the second parity. -/
private theorem run_columns {w : List (Move n)} (hw : ∀ m ∈ w, m.isRight) (x y : Fin n)
    (s : Bool × Bool) :
    run w x y s = (s.1, s.2 ^^ decide (Odd (w.count (.inr (mirror x s.1))))) := by
  induction w with
  | nil => simp [run]
  | cons m w ih =>
    change step x y m (run w x y s) = _
    rw [ih fun m hm => hw m (List.mem_cons_of_mem _ hm)]
    rcases m with j | j
    · simpa using hw _ List.mem_cons_self
    · simp only [step, List.count_cons]
      by_cases h : j = mirror x s.1 <;> simp [h, Nat.odd_add_one, -Nat.not_odd_iff_even]

private theorem even_count_filter {v : List (Move n)} (he : ∀ m, Even (v.count m))
    (p : Move n → Bool) (m : Move n) : Even ((v.filter p).count m) := by
  by_cases h : p m
  · rw [List.count_filter h]
    exact he m
  · rw [List.count_eq_zero.2 (by simp [h])]
    exact Even.zero

/-- Flips of one block, each occurring evenly often, have no effect on another block. -/
private theorem run_of_ne {b : Fin n × Fin n} {v : List (Move n)} (hb : ∀ m ∈ v, near b m)
    (he : ∀ m, Even (v.count m)) {x y : Fin n} (h : b ≠ block x y) (s : Bool × Bool) :
    run v x y s = s := by
  have hf := even_count_filter he (near (block x y))
  rw [← run_filter]
  by_cases h₂ : b.2 = low y
  · have h₁ : b.1 ≠ low x := fun h₁ => h (Prod.ext h₁ h₂)
    rw [run_rows]
    · simp [Nat.not_odd_iff_even.2 (hf _)]
    · rintro (j | j) hm
      · rfl
      · rw [List.mem_filter, near_inr] at hm
        exact absurd ((near_inr.1 (hb _ hm.1)).symm.trans hm.2) h₁
  · rw [run_columns]
    · simp [Nat.not_odd_iff_even.2 (hf _)]
    · rintro (j | j) hm
      · rw [List.mem_filter, near_inl] at hm
        exact absurd ((near_inl.1 (hb _ hm.1)).symm.trans hm.2) h₂
      · rfl

private theorem run_flatMap {f : Fin n × Fin n → List (Move n)} (hf : ∀ b, ∀ m ∈ f b, near b m)
    (he : ∀ b m, Even ((f b).count m)) (x y : Fin n) (s : Bool × Bool) :
    ∀ B : List (Fin n × Fin n), B.Nodup →
      run (B.flatMap f) x y s = if block x y ∈ B then run (f (block x y)) x y s else s
  | [], _ => rfl
  | b :: B, hB => by
    rw [List.flatMap_cons, run_append, run_flatMap hf he x y s B hB.of_cons]
    by_cases h : b = block x y
    · subst h
      simp [(List.nodup_cons.1 hB).1]
    · rw [run_of_ne (hf b) (he b) h]
      simp [Ne.symm h]

/-- Let `f` map lists to a finite type so that the value on `m :: u` depends only on `m` and on the
value on `u`. Every list has the value of a list of its elements that is shorter than the size of
the type. -/
private theorem exists_short {α S : Type*} [Fintype S] (f : List α → S)
    (hf : ∀ m u v, f u = f v → f (m :: u) = f (m :: v)) (w : List α) :
    ∃ v, v.length < Fintype.card S ∧ (∀ m ∈ v, m ∈ w) ∧ f v = f w := by
  have happ (p : List α) {u v : List α} (h : f u = f v) : f (p ++ u) = f (p ++ v) := by
    induction p with
    | nil => exact h
    | cons m p ih => exact hf m _ _ ih
  induction hk : w.length using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    subst hk
    by_cases hlt : w.length < Fintype.card S
    · exact ⟨w, hlt, fun _ h => h, rfl⟩
    obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (w.length + 1) => f (w.drop i)) (by simp; omega)
    wlog h : i < j generalizing i j
    · exact this j i hij.symm he.symm (lt_of_le_of_ne (not_lt.1 h) hij.symm)
    have h' : (i : ℕ) < j := h
    have hj := j.2
    obtain ⟨v, hv, hm, hfv⟩ := ih (w.take i ++ w.drop j).length
      (by simp only [List.length_append, List.length_take, List.length_drop]; omega) _ rfl
    refine ⟨v, hv, fun m hmv => ?_, hfv.trans ?_⟩
    · exact (List.mem_append.1 (hm m hmv)).elim List.mem_of_mem_take List.mem_of_mem_drop
    · rw [← happ (w.take i) he, List.take_append_drop]

/-- Adding the parities `t`. -/
private def twist (t s : Bool × Bool) : Bool × Bool := (t.1 ^^ s.1, t.2 ^^ s.2)

private theorem run_mirror (w : List (Move n)) (x y : Fin n) (t s : Bool × Bool) :
    run w (mirror x t.1) (mirror y t.2) s = twist t (run w x y (twist t s)) := by
  induction w with
  | nil => simp [run, twist]
  | cons m w ih =>
    change step _ _ m (run w _ _ s) = twist t (step x y m (run w x y (twist t s)))
    rw [ih]
    obtain ⟨i, j⟩ := t
    rcases run w x y (twist (i, j) s) with ⟨r, c⟩
    rcases m with k | k <;> cases i <;> cases j <;> cases r <;> cases c <;>
      simp [step, mirror, twist] <;> split_ifs <;> simp_all

/-- Flips of one block, each occurring evenly often, can be replaced by at most `4096` such
flips. -/
private theorem exists_short_block (b : Fin n × Fin n) {v : List (Move n)}
    (hb : ∀ m ∈ v, near b m) (he : ∀ m, Even (v.count m)) :
    ∃ v' : List (Move n), v'.length ≤ 4096 ∧ (∀ m ∈ v', near b m) ∧ (∀ m, Even (v'.count m)) ∧
      ∀ x y s, block x y = b → run v' x y s = run v x y s := by
  -- The effect on the block, one of `4 ^ 4` maps, and the parities of the numbers of times that its
  -- two row flips and its two column flips occur.
  let f (v : List (Move n)) : (Bool × Bool → Bool × Bool) × (Bool → Bool) × (Bool → Bool) :=
    (run v b.1 b.2, fun i => decide (Odd (v.count (.inl (mirror b.2 i)))),
      fun i => decide (Odd (v.count (.inr (mirror b.1 i)))))
  obtain ⟨v', hl, hm, hf⟩ := exists_short f (fun m u v h => by
    simp only [f, Prod.mk.injEq, funext_iff, decide_eq_decide] at h ⊢
    refine ⟨fun s => congrArg (step b.1 b.2 m) (h.1 s), fun i => ?_, fun i => ?_⟩ <;>
      simp only [List.count_cons, Nat.odd_add, h]) v
  simp only [f, Prod.mk.injEq, funext_iff, decide_eq_decide] at hf
  refine ⟨v', hl.le.trans (by simp), fun m h => hb m (hm m h), fun m => ?_, ?_⟩
  · by_cases h : near b m
    · rcases m with j | j
      · obtain ⟨i, hi⟩ := exists_mirror j
        rw [near_inl.1 h] at hi
        rw [hi, ← Nat.not_odd_iff_even, hf.2.1, Nat.not_odd_iff_even]
        exact he _
      · obtain ⟨i, hi⟩ := exists_mirror j
        rw [near_inr.1 h] at hi
        rw [hi, ← Nat.not_odd_iff_even, hf.2.2, Nat.not_odd_iff_even]
        exact he _
    · rw [List.count_eq_zero.2 fun h' => h (hb m (hm m h'))]
      exact Even.zero
  · rintro x y s rfl
    obtain ⟨i, hi⟩ := exists_mirror x
    obtain ⟨j, hj⟩ := exists_mirror y
    have h (w) := run_mirror w (low x) (low y) (i, j) s
    simp only [← hi, ← hj] at h
    rw [h, h]
    exact congrArg _ (hf.1 _)

/-- Every sequence of flips has the effect of one that is no longer and has at most
`4096 n² + 2 n` flips. -/
private theorem exists_short_run (w : List (Move n)) :
    ∃ w' : List (Move n), w'.length ≤ w.length ∧ w'.length ≤ 4096 * (n * n) + 2 * n ∧
      ∀ x y s, run w' x y s = run w x y s := by
  by_cases hw : w.length ≤ 4096 * (n * n) + 2 * n
  · exact ⟨w, le_rfl, hw, fun _ _ _ => rfl⟩
  -- `o` lists the flips that occur oddly often in `w`; every flip occurs evenly often in `u`.
  let o := (Finset.univ : Finset (Move n)).toList.filter fun m => decide (Odd (w.count m))
  let u := w ++ o.reverse
  have hu (m) : Even (u.count m) := by
    rw [List.count_append, List.count_reverse]
    by_cases h : Odd (w.count m)
    · rw [List.count_filter (by simpa using h),
        List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)]
      exact h.add_one
    · rw [(List.count_eq_zero (l := o)).2 (by simp [o, h])]
      exact Nat.not_odd_iff_even.1 h
  choose f hfl hfb hfe hf using fun b => exists_short_block b (v := u.filter (near b))
    (fun m h => (List.mem_filter.1 h).2) (even_count_filter hu _)
  let B := (Finset.univ : Finset (Fin n × Fin n)).toList
  have hB : (B.flatMap f).length ≤ 4096 * (n * n) := by
    rw [List.length_flatMap]
    refine (List.sum_le_length_nsmul _ 4096 (List.forall_mem_map.2 fun b _ => hfl b)).trans ?_
    simp [B, mul_comm]
  have ho : o.length ≤ 2 * n := (List.length_filter_le _ _).trans (by simp [two_mul])
  refine ⟨B.flatMap f ++ o, ?_, ?_, fun x y s => ?_⟩
  · rw [List.length_append]
    omega
  · rw [List.length_append]
    omega
  · rw [run_append, run_flatMap hfb hfe x y _ B (Finset.nodup_toList _),
      ite_eq_left (by simp [B]), hf _ x y _ rfl, run_filter, run_append, run_reverse]

end Track

/-! ### The check -/

/-- A flip in a certificate: `(false, j)` flips row `j` and `(true, j)` flips column `j`. -/
private abbrev Flip := Bool × ℕ

/-- The colours of the top, bottom, `+x`, `-x`, `+y` and `-y` faces of a solved puzzle. -/
private abbrev Colours := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- A certificate: flips that turn the configuration into a placement of the solved puzzle, flips
that turn it into some solved puzzle, and the colours of that solved puzzle. -/
private abbrev Certificate := List Flip × List Flip × Colours

/-- A cubie on which flips act: the column and the row where it started, each with its mirror
image, and the state of `step`. -/
private abbrev Cubie := (ℕ × ℕ) × (ℕ × ℕ) × Bool × Bool

/-- One flip on a cubie, as in `step`. -/
private def flipCubie (q : Cubie × Flip) : Cubie :=
  if q.2.1 then
    if q.2.2 = (if q.1.2.2.1 then q.1.1.2 else q.1.1.1) then
      (q.1.1, q.1.2.1, q.1.2.2.1, !q.1.2.2.2) else q.1
  else
    if q.2.2 = (if q.1.2.2.2 then q.1.2.1.2 else q.1.2.1.1) then
      (q.1.1, q.1.2.1, !q.1.2.2.1, q.1.2.2.2) else q.1

/-- The parities of the numbers of row flips and of column flips in `l` that move the cubie which
starts at `(x, y)`, when the flips `l` are applied in order. -/
private def parities (n : ℕ) (l : List Flip) (x y : ℕ) : Bool × Bool :=
  (l.foldl (fun q m => flipCubie (q, m)) ((x, n - (x + 1)), (y, n - (y + 1)), false, false)).2.2

/-- The sticker `e` of the cubie which starts at `(x, y)` has the colour `a` if `g` holds of the
`parities` of the cubie, and the colour `b` otherwise. -/
private def cell (n : ℕ) (l : List Flip) (g : Bool → Bool → Bool) (a b x y e : ℕ) : Bool :=
  decide (e = if g (parities n l x y).1 (parities n l x y).2 then a else b)

/-- The flips `l`, applied in order, turn the configuration of `i` into the solved puzzle with
colours `k`: every sticker has the colour of the face on which it ends. -/
private def fits (i : RubiksSquareInstance) (l : List Flip) (k : Colours) : Bool :=
  (i.2.1.zipIdx.all fun r => r.1.zipIdx.all fun e =>
      cell i.1 l (· == ·) k.1 k.2.1 e.2 r.2 e.1) &&
    (i.2.2.1.zipIdx.all fun r => r.1.zipIdx.all fun e =>
      cell i.1 l (· == ·) k.2.1 k.1 e.2 r.2 e.1) &&
    (i.2.2.2.1.zipIdx.all fun e =>
      cell i.1 l (fun r _ => r) k.2.2.2.1 k.2.2.1 (i.1 - 1) e.2 e.1) &&
    (i.2.2.2.2.1.zipIdx.all fun e =>
      cell i.1 l (fun r _ => r) k.2.2.1 k.2.2.2.1 0 e.2 e.1) &&
    (i.2.2.2.2.2.1.zipIdx.all fun e =>
      cell i.1 l (fun _ c => c) k.2.2.2.2.2 k.2.2.2.2.1 e.2 (i.1 - 1) e.1) &&
    (i.2.2.2.2.2.2.1.zipIdx.all fun e =>
      cell i.1 l (fun _ c => c) k.2.2.2.2.1 k.2.2.2.2.2 e.2 0 e.1)

/-- A list of `n` colours. -/
private def side (n : ℕ) (l : List ℕ) : Bool :=
  decide (l.length = n) && l.all fun c => decide (c < 6)

/-- The conditions of `WellFormed` on the side length, the lengths of the lists and the range of
the colours. -/
private def shape (i : RubiksSquareInstance) : Bool :=
  decide (0 < i.1) && (decide (i.2.1.length = i.1) && i.2.1.all (side i.1)) &&
    (decide (i.2.2.1.length = i.1) && i.2.2.1.all (side i.1)) && side i.1 i.2.2.2.1 &&
    side i.1 i.2.2.2.2.1 && side i.1 i.2.2.2.2.2.1 && side i.1 i.2.2.2.2.2.2.1

/-- The colours of the configurations in `solvedPlacements n`. -/
private def placements (n : ℕ) : List Colours :=
  [(0, 1, 2, 3, 4, 5), (0, 1, 5, 4, 2, 3)] ++
    if decide (n = 1) then
      [(4, 5, 2, 3, 1, 0), (4, 5, 0, 1, 2, 3), (3, 2, 0, 1, 4, 5), (3, 2, 5, 4, 0, 1)]
    else []

/-- The six colours are pairwise different. -/
private def distinct (k : Colours) : Bool :=
  !decide (k.1 = k.2.1) && !decide (k.1 = k.2.2.1) && !decide (k.1 = k.2.2.2.1) &&
    !decide (k.1 = k.2.2.2.2.1) && !decide (k.1 = k.2.2.2.2.2) &&
    !decide (k.2.1 = k.2.2.1) && !decide (k.2.1 = k.2.2.2.1) &&
    !decide (k.2.1 = k.2.2.2.2.1) && !decide (k.2.1 = k.2.2.2.2.2) &&
    !decide (k.2.2.1 = k.2.2.2.1) && !decide (k.2.2.1 = k.2.2.2.2.1) &&
    !decide (k.2.2.1 = k.2.2.2.2.2) && !decide (k.2.2.2.1 = k.2.2.2.2.1) &&
    !decide (k.2.2.2.1 = k.2.2.2.2.2) && !decide (k.2.2.2.2.1 = k.2.2.2.2.2)

/-- The check of a certificate against an instance. -/
private def check (p : RubiksSquareInstance × Certificate) : Bool :=
  shape p.1 && (p.2.1 ++ p.2.2.1).all (fun m => decide (m.2 < p.1.1)) &&
    (placements p.1.1).any (fun k => fits p.1 p.2.1 k) &&
    decide (p.2.2.1.length < p.1.2.2.2.2.2.2.2 + 1) && distinct p.2.2.2 &&
    fits p.1 p.2.2.1 p.2.2.2

/-! ### The check is correct -/

section Correct

variable {n : ℕ}

/-- The certificate form of a flip. -/
private def code : Move n → Flip
  | .inl j => (false, j)
  | .inr j => (true, j)

/-- The solved puzzle with colours `k`. -/
private def mono (n : ℕ) (k : Colours) : Config n :=
  monoConfig n k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2

private theorem solvedPlacements_eq (n : ℕ) :
    solvedPlacements n = (placements n).map (mono n) := by
  by_cases h : n = 1 <;> simp [solvedPlacements, placements, mono, h]

private theorem distinct_iff (k : Colours) :
    distinct k = true ↔ [k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, k.2.2.2.2.2].Nodup := by
  simp [distinct, and_assoc]

private theorem exists_code {l : List Flip} (h : ∀ m ∈ l, m.2 < n) :
    ∃ w : List (Move n), w.map code = l := by
  change l ∈ Set.range (List.map code)
  rw [Set.range_list_map]
  rintro ⟨b, j⟩ hm
  have hj := h _ hm
  cases b
  · exact ⟨.inl ⟨j, hj⟩, rfl⟩
  · exact ⟨.inr ⟨j, hj⟩, rfl⟩

private theorem parities_eq (w : List (Move n)) (x y : Fin n) :
    parities n (w.map code) x y = run w.reverse x y (false, false) := by
  have key (w : List (Move n)) : (w.map code).foldr (fun m q => flipCubie (q, m))
      (((x : ℕ), n - (x + 1)), ((y : ℕ), n - (y + 1)), false, false) =
        (((x : ℕ), n - (x + 1)), ((y : ℕ), n - (y + 1)), run w x y (false, false)) := by
    induction w with
    | nil => rfl
    | cons m w ih =>
      rw [List.map_cons, List.foldr_cons, ih]
      change _ = (_, _, step x y m (run w x y (false, false)))
      rcases run w x y (false, false) with ⟨r, c⟩
      rcases m with j | j <;> cases r <;> cases c <;>
        simp [flipCubie, code, step, mirror, Fin.ext_iff, Fin.val_rev] <;> split_ifs <;> rfl
  rw [parities, ← List.foldr_reverse, ← List.map_reverse, key]

private theorem all_zipIdx {α : Type} {l : List α} (hl : l.length = n) (P : α × ℕ → Bool)
    (d : α) : l.zipIdx.all P = true ↔ ∀ x : Fin n, P (l.getD x d, x) = true := by
  subst hl
  rw [List.all_eq_true]
  constructor
  · intro h x
    refine h _ ?_
    rw [List.mem_zipIdx_iff_getElem?, List.getD_eq_getElem _ _ x.2]
    simp
  · rintro h ⟨a, j⟩ hm
    rw [List.mem_zipIdx_iff_getElem?] at hm
    obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.1 hm
    have := h ⟨j, hj⟩
    rwa [List.getD_eq_getElem _ _ hj, he] at this

private theorem side_iff {l : List ℕ} : side n l = true ↔ l.length = n ∧ ∀ c ∈ l, c < 6 := by
  simp [side]

private theorem shape_iff {i : RubiksSquareInstance} : shape i = true ↔ 1 ≤ i.1 ∧
    i.2.1.length = i.1 ∧ (∀ row ∈ i.2.1, row.length = i.1 ∧ ∀ c ∈ row, c < 6) ∧
    i.2.2.1.length = i.1 ∧ (∀ row ∈ i.2.2.1, row.length = i.1 ∧ ∀ c ∈ row, c < 6) ∧
    i.2.2.2.1.length = i.1 ∧ (∀ c ∈ i.2.2.2.1, c < 6) ∧
    i.2.2.2.2.1.length = i.1 ∧ (∀ c ∈ i.2.2.2.2.1, c < 6) ∧
    i.2.2.2.2.2.1.length = i.1 ∧ (∀ c ∈ i.2.2.2.2.2.1, c < 6) ∧
    i.2.2.2.2.2.2.1.length = i.1 ∧ (∀ c ∈ i.2.2.2.2.2.2.1, c < 6) := by
  simp only [shape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, side_iff, and_assoc,
    Nat.succ_le_iff]

/-- A sequence of flips is undone by the same flips in the reverse order. -/
private theorem foldl_eq_iff [NeZero n] (w : List (Move n)) (C D : Config n) :
    w.foldl (fun C m => applyMove m C) C = D ↔
      w.reverse.foldl (fun C m => applyMove m C) D = C := by
  have key (w : List (Move n)) (C : Config n) :
      w.reverse.foldl (fun C m => applyMove m C) (w.foldl (fun C m => applyMove m C) C) = C := by
    have h (x y : Fin n) : run (w ++ w.reverse) x y (false, false) = (false, false) := by
      have := run_reverse w.reverse x y (false, false)
      rwa [List.reverse_reverse, ← run_append] at this
    rw [← List.foldl_append, foldl_eq_act]
    simp [h, act, mirror]
  constructor
  · rintro rfl
    exact key w C
  · rintro rfl
    simpa using key w.reverse D

/-- On an instance of the right shape, `fits` tells whether the flips lead to the solved puzzle with
colours `k`. -/
private theorem fits_iff {i : RubiksSquareInstance} (h : shape i = true) (w : List (Move i.1))
    (k : Colours) : fits i (w.map code) k = true ↔
      w.foldl (fun C m => applyMove m C) (config i) = mono i.1 k := by
  obtain ⟨hn, ht, htr, hb, hbr, he, -, hw, -, hno, -, hs, -⟩ := shape_iff.1 h
  have : NeZero i.1 := ⟨by omega⟩
  have hrow {L : List (List ℕ)} (hL : L.length = i.1)
      (hr : ∀ row ∈ L, row.length = i.1 ∧ ∀ c ∈ row, c < 6) (y : Fin i.1) :
      (L.getD y []).length = i.1 := by
    rw [List.getD_eq_getElem _ _ (by omega : (y : ℕ) < L.length)]
    exact (hr _ (List.getElem_mem _)).1
  have hl : i.1 - 1 = (Fin.rev 0 : Fin i.1) := by simp [Fin.val_rev]
  have hx₀ (y : Fin i.1) := parities_eq w 0 y
  have hy₀ (x : Fin i.1) := parities_eq w x 0
  rw [Fin.val_zero] at hx₀ hy₀
  rw [foldl_eq_iff, foldl_eq_act]
  simp only [fits, act, mono, monoConfig, config, Bool.and_eq_true, and_assoc, Config.mk.injEq]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · rw [all_zipIdx ht _ []]
    simp only [all_zipIdx (hrow ht htr _) _ 0, cell, parities_eq, decide_eq_true_eq, beq_iff_eq,
      funext_iff]
    exact ⟨fun h x y => (h y x).symm, fun h y x => (h x y).symm⟩
  · rw [all_zipIdx hb _ []]
    simp only [all_zipIdx (hrow hb hbr _) _ 0, cell, parities_eq, decide_eq_true_eq, beq_iff_eq,
      funext_iff]
    exact ⟨fun h x y => (h y x).symm, fun h y x => (h x y).symm⟩
  · rw [all_zipIdx he _ 0]
    simp only [cell, hl, parities_eq, decide_eq_true_eq, funext_iff]
    exact forall_congr' fun _ => eq_comm
  · rw [all_zipIdx hw _ 0]
    simp only [cell, hx₀, decide_eq_true_eq, funext_iff]
    exact forall_congr' fun _ => eq_comm
  · rw [all_zipIdx hno _ 0]
    simp only [cell, hl, parities_eq, decide_eq_true_eq, funext_iff]
    exact forall_congr' fun _ => eq_comm
  · rw [all_zipIdx hs _ 0]
    simp only [cell, hy₀, decide_eq_true_eq, funext_iff]
    exact forall_congr' fun _ => eq_comm

/-- A passing certificate gives a well-formed, feasible instance. -/
private theorem check_sound {i : RubiksSquareInstance} {c : Certificate}
    (h : check (i, c) = true) : WellFormed i ∧ RubiksSquareFeasible i := by
  obtain ⟨l₁, l₂, k₂⟩ := c
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hs, hall⟩, k₁, hk₁, hf₁⟩, hlen⟩, hd⟩, hf₂⟩ := h
  obtain ⟨w₁, rfl⟩ := exists_code fun m hm => hall m (List.mem_append_left _ hm)
  obtain ⟨w₂, rfl⟩ := exists_code fun m hm => hall m (List.mem_append_right _ hm)
  rw [fits_iff hs] at hf₁ hf₂
  obtain ⟨hn, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩ := shape_iff.1 hs
  have : NeZero i.1 := ⟨by omega⟩
  refine ⟨⟨hn, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, mono i.1 k₁, ?_, w₁.reverse,
    (foldl_eq_iff _ _ _).1 hf₁⟩, w₂, ?_, ?_⟩
  · rw [solvedPlacements_eq]
    exact List.mem_map_of_mem hk₁
  · rw [List.length_map] at hlen
    exact Nat.le_of_lt_succ hlen
  · rw [hf₂]
    exact ⟨_, _, _, _, _, _, (distinct_iff k₂).1 hd, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Every sticker has a colour below `6`. -/
private def Small (C : Config n) : Prop :=
  (∀ x y, C.top x y < 6) ∧ (∀ x y, C.bottom x y < 6) ∧ (∀ y, C.east y < 6) ∧
    (∀ y, C.west y < 6) ∧ (∀ x, C.north x < 6) ∧ ∀ x, C.south x < 6

private theorem small_foldl [NeZero n] {C : Config n} (h : Small C) (w : List (Move n)) :
    Small (w.foldl (fun C m => applyMove m C) C) := by
  rw [foldl_eq_act]
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  refine ⟨fun x y => ?_, fun x y => ?_, fun y => ?_, fun y => ?_, fun x => ?_, fun x => ?_⟩ <;>
    simp only [act] <;> split_ifs <;> apply_assumption

private theorem small_config {i : RubiksSquareInstance} (h : shape i = true) :
    Small (config i) := by
  obtain ⟨-, ht, htr, hb, hbr, he, he', hw, hw', hno, hno', hs, hs'⟩ := shape_iff.1 h
  have entry {l : List ℕ} (hl : l.length = i.1) (hc : ∀ c ∈ l, c < 6) (x : Fin i.1) :
      l.getD x 0 < 6 := by
    rw [List.getD_eq_getElem _ _ (by omega : (x : ℕ) < l.length)]
    exact hc _ (List.getElem_mem _)
  have entry₂ {L : List (List ℕ)} (hL : L.length = i.1)
      (hr : ∀ row ∈ L, row.length = i.1 ∧ ∀ c ∈ row, c < 6) (x y : Fin i.1) :
      (L.getD y []).getD x 0 < 6 := by
    have hrow := hr (L.getD y []) (by
      rw [List.getD_eq_getElem _ _ (by omega : (y : ℕ) < L.length)]
      exact List.getElem_mem _)
    exact entry hrow.1 hrow.2 x
  exact ⟨entry₂ ht htr, entry₂ hb hbr, entry he he', entry hw hw', entry hno hno', entry hs hs'⟩

private theorem length_encode_flips {N : ℕ} {w : List (Move n)} (hw : w.length ≤ N) :
    (bitEncode (w.map code)).length ≤ N * (2 * n + 7) := by
  have hc (m : Move n) : (bitEncode (code m)).length ≤ n + 3 := by
    have hj (j : Fin n) : (j : ℕ).size ≤ n := Nat.size_le.2 (j.2.trans Nat.lt_two_pow_self)
    rcases m with j | j <;> have := hj j <;>
      simp only [code, PolyRaw.encode_pair, PolyRaw.encode_bool, List.length_append, length_delimit,
        List.length_singleton, BinaryNatEncoding.length_bitEncode] <;> omega
  refine (MaximumLeafSpanningTree.length_encode_list_le _ (B := n + 3)
    (List.forall_mem_map.2 fun m _ => hc m)).trans ?_
  rw [List.length_map]
  exact Nat.mul_le_mul hw (by omega)

private theorem length_encode_colours {k : Colours} (h₁ : k.1 < 6) (h₂ : k.2.1 < 6)
    (h₃ : k.2.2.1 < 6) (h₄ : k.2.2.2.1 < 6) (h₅ : k.2.2.2.2.1 < 6) (h₆ : k.2.2.2.2.2 < 6) :
    (bitEncode k).length ≤ 38 := by
  have hs {c : ℕ} (h : c < 6) : c.size ≤ 3 := Nat.size_le.2 (by omega)
  have := hs h₁
  have := hs h₂
  have := hs h₃
  have := hs h₄
  have := hs h₅
  have := hs h₆
  simp only [PolyRaw.encode_prod, List.length_append, length_delimit,
    BinaryNatEncoding.length_bitEncode]
  omega

/-- A well-formed, feasible instance has a passing certificate of polynomial length. -/
private theorem check_complete {i : RubiksSquareInstance} (hw : WellFormed i)
    (hf : RubiksSquareFeasible i) :
    ∃ c : Certificate, check (i, c) = true ∧
      (bitEncode c).length ≤ 4 * (4096 * (i.1 * i.1) + 2 * i.1) * (2 * i.1 + 7) + 40 := by
  obtain ⟨hn, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, C₀, hC₀, w₁, hw₁⟩ := hw
  have hs := shape_iff.2 ⟨hn, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩
  obtain ⟨w₂, hlen, t, b, e, w, no, so, hd, ht, hb, he, hw', hno, hso⟩ := hf
  have : NeZero i.1 := ⟨by omega⟩
  rw [solvedPlacements_eq] at hC₀
  obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.1 hC₀
  have hk₂ : w₂.foldl (fun C m => applyMove m C) (config i) = mono i.1 (t, b, e, w, no, so) := by
    cases h : w₂.foldl (fun C m => applyMove m C) (config i) with
    | mk =>
      rw [h] at ht hb he hw' hno hso
      simp only [mono, monoConfig, Config.mk.injEq, funext_iff]
      exact ⟨ht, hb, he, hw', hno, hso⟩
  have hsmall : Small (mono i.1 (t, b, e, w, no, so)) := hk₂ ▸ small_foldl (small_config hs) w₂
  rw [← List.reverse_reverse w₁, ← foldl_eq_iff] at hw₁
  obtain ⟨v₁, -, hv₁, hr₁⟩ := exists_short_run w₁.reverse
  obtain ⟨v₂, hle, hv₂, hr₂⟩ := exists_short_run w₂
  have hf₁ : fits i (v₁.map code) k₁ = true := by
    rw [fits_iff hs, ← hw₁, foldl_eq_act, foldl_eq_act]
    simp only [hr₁]
  have hf₂ : fits i (v₂.map code) (t, b, e, w, no, so) = true := by
    rw [fits_iff hs, ← hk₂, foldl_eq_act, foldl_eq_act]
    simp only [hr₂]
  refine ⟨(v₁.map code, v₂.map code, t, b, e, w, no, so), ?_, ?_⟩
  · have hcode (v : List (Move i.1)) : ∀ m ∈ v.map code, m.2 < i.1 :=
      List.forall_mem_map.2 fun m _ => by rcases m with j | j <;> exact j.2
    simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨hs, fun m hm => ?_⟩, k₁, hk₁, hf₁⟩, ?_⟩, (distinct_iff _).2 hd⟩, hf₂⟩
    · exact (List.mem_append.1 hm).elim (hcode v₁ m) (hcode v₂ m)
    · rw [List.length_map]
      omega
  · have hl₁ := length_encode_flips hv₁
    have hl₂ := length_encode_flips hv₂
    have hl₃ := length_encode_colours (k := (t, b, e, w, no, so)) (hsmall.1 0 0) (hsmall.2.1 0 0)
      (hsmall.2.2.1 0) (hsmall.2.2.2.1 0) (hsmall.2.2.2.2.1 0) (hsmall.2.2.2.2.2 0)
    rw [PolyRaw.encode_pair, PolyRaw.encode_pair, Nat.mul_assoc]
    simp only [List.length_append, length_delimit]
    omega

end Correct

/-! ### The check is polynomial-time -/

section Poly

variable {α : Type} [BitstringEncoding α]

private theorem polyAnd {p q : α → Bool} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw fun a => p a && q a := PolyRaw.boolOp and hp hq

private theorem polyNot {p : α → Bool} (hp : PolyRaw p) : PolyRaw fun a => !p a :=
  PolyRaw.boolOp (fun b _ => !b) hp hp

private theorem polyEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (PolyRaw.pair hf hg).comp PolyRaw.natEq

private theorem polyLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (PolyRaw.pair hf hg).comp PolyRaw.natLt

private theorem polySub {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a - g a := (PolyRaw.pair hf hg).comp BinaryNatArith.natSub_raw

private theorem polyAll {δ : Type} [BitstringEncoding δ] {h : α → List δ} {f : α → δ → Bool}
    (hh : PolyRaw h) (hf : PolyRaw fun p : α × δ => f p.1 p.2) :
    PolyRaw fun a => (h a).all (f a) := by
  have h₁ := PolyRaw.listFlatMap (f := fun a d => if f a d then [] else [true]) hh
    (PolyRaw.ite hf PolyRaw.nil (PolyRaw.const [true]))
  refine (h₁.comp (PolyRaw.of_bits polyIsEmpty)).congr fun a => ?_
  induction h a with
  | nil => rfl
  | cons d l ih =>
    rw [List.flatMap_cons, List.all_cons, ← ih]
    cases f a d <;> simp

private theorem polyFlipCubie : PolyRaw flipCubie := by
  have hq : PolyRaw fun q : Cubie × Flip => q.1 := PolyRaw.fst
  have hm : PolyRaw fun q : Cubie × Flip => q.2 := PolyRaw.snd
  have hx := hq.comp PolyRaw.fst
  have hy := (hq.comp PolyRaw.snd).comp PolyRaw.fst
  have hr := ((hq.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  have hc := ((hq.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd
  have hj := hm.comp PolyRaw.snd
  have h := PolyRaw.ite (hm.comp PolyRaw.fst)
    (PolyRaw.ite (polyEq hj (PolyRaw.ite hr (hx.comp PolyRaw.snd) (hx.comp PolyRaw.fst)))
      (PolyRaw.pair hx (PolyRaw.pair hy (PolyRaw.pair hr (polyNot hc)))) hq)
    (PolyRaw.ite (polyEq hj (PolyRaw.ite hc (hy.comp PolyRaw.snd) (hy.comp PolyRaw.fst)))
      (PolyRaw.pair hx (PolyRaw.pair hy (PolyRaw.pair (polyNot hr) hc))) hq)
  exact h.congr fun q => by simp only [flipCubie, decide_eq_true_eq]

private theorem length_encode_foldl (l : List Flip) (q : Cubie) :
    (bitEncode (l.foldl (fun q m => flipCubie (q, m)) q)).length = (bitEncode q).length := by
  induction l generalizing q with
  | nil => rfl
  | cons m l ih =>
    rw [List.foldl_cons, ih]
    unfold flipCubie
    split_ifs <;> simp [PolyRaw.encode_prod, PolyRaw.encode_bool]

private theorem polyParities {n x y : α → ℕ} {l : α → List Flip} (hn : PolyRaw n) (hl : PolyRaw l)
    (hx : PolyRaw x) (hy : PolyRaw y) : PolyRaw fun a => parities (n a) (l a) (x a) (y a) := by
  have hf := PolyRaw.foldl polyFlipCubie Polynomial.X fun q l => by
    rw [length_encode_foldl, PolyRaw.encode_pair q l, Polynomial.eval_X, List.length_append,
      length_delimit]
    omega
  have hz {z : α → ℕ} (hz : PolyRaw z) : PolyRaw fun a => (z a, n a - (z a + 1)) :=
    PolyRaw.pair hz (polySub hn (hz.comp PolyRaw.succ))
  exact (((PolyRaw.pair (PolyRaw.pair (hz hx) (PolyRaw.pair (hz hy)
    (PolyRaw.const (false, false)))) hl).comp hf).comp PolyRaw.snd).comp PolyRaw.snd

private theorem polyCell {n b₁ b₂ x y e : α → ℕ} {l : α → List Flip} (g : Bool → Bool → Bool)
    (hn : PolyRaw n) (hl : PolyRaw l) (h₁ : PolyRaw b₁) (h₂ : PolyRaw b₂) (hx : PolyRaw x)
    (hy : PolyRaw y) (he : PolyRaw e) :
    PolyRaw fun a => cell (n a) (l a) g (b₁ a) (b₂ a) (x a) (y a) (e a) := by
  have hs := polyParities hn hl hx hy
  exact polyEq he
    (PolyRaw.ite (PolyRaw.boolOp g (hs.comp PolyRaw.fst) (hs.comp PolyRaw.snd)) h₁ h₂)

private theorem polySide {n : α → ℕ} {l : α → List ℕ} (hn : PolyRaw n) (hl : PolyRaw l) :
    PolyRaw fun a => side (n a) (l a) :=
  polyAnd (polyEq (hl.comp PolyRaw.length) hn)
    (polyAll (f := fun _ c => decide (c < 6)) hl (polyLt PolyRaw.snd (PolyRaw.const 6)))

private theorem polyFits {i : α → RubiksSquareInstance} {l : α → List Flip} {k : α → Colours}
    (hi : PolyRaw i) (hl : PolyRaw l) (hk : PolyRaw k) :
    PolyRaw fun a => fits (i a) (l a) (k a) := by
  have hi₁ := hi.comp PolyRaw.snd
  have hi₂ := hi₁.comp PolyRaw.snd
  have hi₃ := hi₂.comp PolyRaw.snd
  have hi₄ := hi₃.comp PolyRaw.snd
  have hi₅ := hi₄.comp PolyRaw.snd
  have hi₆ := hi₅.comp PolyRaw.snd
  have hn := hi.comp PolyRaw.fst
  have hn' := polySub hn (PolyRaw.const 1)
  have hk₁ := hk.comp PolyRaw.snd
  have hk₂ := hk₁.comp PolyRaw.snd
  have hk₃ := hk₂.comp PolyRaw.snd
  have hk₄ := hk₃.comp PolyRaw.snd
  have hF {β : Type} [BitstringEncoding β] {f : α → β} (hf : PolyRaw f) :
      PolyRaw fun p : α × (ℕ × ℕ) => f p.1 := PolyRaw.fst.comp hf
  have hF₂ {β : Type} [BitstringEncoding β] {f : α → β} (hf : PolyRaw f) :
      PolyRaw fun p : (α × (List ℕ × ℕ)) × (ℕ × ℕ) => f p.1.1 :=
    (PolyRaw.fst.comp PolyRaw.fst).comp hf
  have hv : PolyRaw fun p : α × (ℕ × ℕ) => p.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have hj : PolyRaw fun p : α × (ℕ × ℕ) => p.2.2 := PolyRaw.snd.comp PolyRaw.snd
  have face {L : α → List (List ℕ)} {b₁ b₂ : α → ℕ} (hL : PolyRaw L) (h₁ : PolyRaw b₁)
      (h₂ : PolyRaw b₂) : PolyRaw fun a => (L a).zipIdx.all fun r => r.1.zipIdx.all fun e =>
        cell (i a).1 (l a) (· == ·) (b₁ a) (b₂ a) e.2 r.2 e.1 :=
    polyAll (hL.comp PolyRaw.zipIdx) (polyAll ((PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.zipIdx)
      (polyCell _ (hF₂ hn) (hF₂ hl) (hF₂ h₁) (hF₂ h₂) (PolyRaw.snd.comp PolyRaw.snd)
        ((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.snd) (PolyRaw.snd.comp PolyRaw.fst)))
  exact polyAnd (polyAnd (polyAnd (polyAnd (polyAnd
    (face (hi₁.comp PolyRaw.fst) (hk.comp PolyRaw.fst) (hk₁.comp PolyRaw.fst))
    (face (hi₂.comp PolyRaw.fst) (hk₁.comp PolyRaw.fst) (hk.comp PolyRaw.fst)))
    (polyAll ((hi₃.comp PolyRaw.fst).comp PolyRaw.zipIdx) (polyCell _ (hF hn) (hF hl)
      (hF (hk₃.comp PolyRaw.fst)) (hF (hk₂.comp PolyRaw.fst)) (hF hn') hj hv)))
    (polyAll ((hi₄.comp PolyRaw.fst).comp PolyRaw.zipIdx) (polyCell _ (hF hn) (hF hl)
      (hF (hk₂.comp PolyRaw.fst)) (hF (hk₃.comp PolyRaw.fst)) (PolyRaw.const 0) hj hv)))
    (polyAll ((hi₅.comp PolyRaw.fst).comp PolyRaw.zipIdx) (polyCell _ (hF hn) (hF hl)
      (hF (hk₄.comp PolyRaw.snd)) (hF (hk₄.comp PolyRaw.fst)) hj (hF hn') hv)))
    (polyAll ((hi₆.comp PolyRaw.fst).comp PolyRaw.zipIdx) (polyCell _ (hF hn) (hF hl)
      (hF (hk₄.comp PolyRaw.fst)) (hF (hk₄.comp PolyRaw.snd)) hj (PolyRaw.const 0) hv))

end Poly

private theorem polyShape : PolyRaw shape := by
  have hn : PolyRaw fun i : RubiksSquareInstance => i.1 := PolyRaw.fst
  have hi₁ : PolyRaw fun i : RubiksSquareInstance => i.2 := PolyRaw.snd
  have hi₂ := hi₁.comp PolyRaw.snd
  have hi₃ := hi₂.comp PolyRaw.snd
  have hi₄ := hi₃.comp PolyRaw.snd
  have hi₅ := hi₄.comp PolyRaw.snd
  have hi₆ := hi₅.comp PolyRaw.snd
  have face {L : RubiksSquareInstance → List (List ℕ)} (hL : PolyRaw L) :
      PolyRaw fun i => decide ((L i).length = i.1) && (L i).all (side i.1) :=
    polyAnd (polyEq (hL.comp PolyRaw.length) hn)
      (polyAll hL (polySide (PolyRaw.fst.comp hn) PolyRaw.snd))
  exact polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyLt (PolyRaw.const 0) hn)
    (face (hi₁.comp PolyRaw.fst))) (face (hi₂.comp PolyRaw.fst)))
    (polySide hn (hi₃.comp PolyRaw.fst))) (polySide hn (hi₄.comp PolyRaw.fst)))
    (polySide hn (hi₅.comp PolyRaw.fst))) (polySide hn (hi₆.comp PolyRaw.fst))

private theorem polyDistinct : PolyRaw distinct := by
  have h₁ : PolyRaw fun k : Colours => k.1 := PolyRaw.fst
  have hk₁ : PolyRaw fun k : Colours => k.2 := PolyRaw.snd
  have hk₂ := hk₁.comp PolyRaw.snd
  have hk₃ := hk₂.comp PolyRaw.snd
  have hk₄ := hk₃.comp PolyRaw.snd
  have h₂ := hk₁.comp PolyRaw.fst
  have h₃ := hk₂.comp PolyRaw.fst
  have h₄ := hk₃.comp PolyRaw.fst
  have h₅ := hk₄.comp PolyRaw.fst
  have h₆ := hk₄.comp PolyRaw.snd
  have ne {f g : Colours → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun k => !decide (f k = g k) := polyNot (polyEq hf hg)
  exact polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd
    (polyAnd (polyAnd (polyAnd (polyAnd (ne h₁ h₂) (ne h₁ h₃)) (ne h₁ h₄)) (ne h₁ h₅)) (ne h₁ h₆))
    (ne h₂ h₃)) (ne h₂ h₄)) (ne h₂ h₅)) (ne h₂ h₆)) (ne h₃ h₄)) (ne h₃ h₅)) (ne h₃ h₆)) (ne h₄ h₅))
    (ne h₄ h₆)) (ne h₅ h₆)

private theorem polyPlacements : PolyRaw placements :=
  (PolyRaw.const _).append
    (PolyRaw.ite (polyEq PolyRaw.id (PolyRaw.const 1)) (PolyRaw.const _) PolyRaw.nil)

private theorem polyCheck : PolyRaw check := by
  have hi : PolyRaw fun p : RubiksSquareInstance × Certificate => p.1 := PolyRaw.fst
  have hc : PolyRaw fun p : RubiksSquareInstance × Certificate => p.2 := PolyRaw.snd
  have hn := hi.comp PolyRaw.fst
  have hb := ((((((hi.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd).comp
    PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd
  have hl₁ := hc.comp PolyRaw.fst
  have hl₂ := (hc.comp PolyRaw.snd).comp PolyRaw.fst
  have hk₂ := (hc.comp PolyRaw.snd).comp PolyRaw.snd
  have hany : PolyRaw fun p : RubiksSquareInstance × Certificate =>
      (placements p.1.1).any fun k => fits p.1 p.2.1 k :=
    (polyNot (polyAll (hn.comp polyPlacements) (polyNot (polyFits (PolyRaw.fst.comp hi)
      (PolyRaw.fst.comp hl₁) PolyRaw.snd)))).congr fun p => List.any_eq_not_all_not.symm
  exact polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (hi.comp polyShape)
    (polyAll (PolyRaw.append hl₁ hl₂) (polyLt (PolyRaw.snd.comp PolyRaw.snd)
      (PolyRaw.fst.comp hn)))) hany) (polyLt (hl₂.comp PolyRaw.length) (hb.comp PolyRaw.succ)))
    (hk₂.comp polyDistinct)) (polyFits hi hl₂ hk₂)

/-! ### Membership in NP -/

/-- The verifier: the instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := RubiksSquareInstance × Certificate) (delimit q.1 ++ q.2)).elim false check

private theorem polyVerify : IsPolyTime verify := by
  have hcn := polyCanonical_nat
  have hdn := polyDecodable_nat
  have hcl := polyCanonical_list hcn
  have hdl := polyDecodable_list hdn
  have hcm := polyCanonical_list (polyCanonical_prod polyCanonical_bool hcn)
  have hdm := polyDecodable_list (polyDecodable_prod polyDecodable_bool hdn)
  have hc : PolyCanonical (RubiksSquareInstance × Certificate) :=
    polyCanonical_prod (polyCanonical_prod hcn (polyCanonical_prod (polyCanonical_list hcl)
      (polyCanonical_prod (polyCanonical_list hcl) (polyCanonical_prod hcl (polyCanonical_prod hcl
        (polyCanonical_prod hcl (polyCanonical_prod hcl hcn)))))))
      (polyCanonical_prod hcm (polyCanonical_prod hcm (polyCanonical_prod hcn (polyCanonical_prod
        hcn (polyCanonical_prod hcn (polyCanonical_prod hcn (polyCanonical_prod hcn hcn)))))))
  have hd : PolyDecodable (RubiksSquareInstance × Certificate) :=
    polyDecodable_prod (polyDecodable_prod hdn (polyDecodable_prod (polyDecodable_list hdl)
      (polyDecodable_prod (polyDecodable_list hdl) (polyDecodable_prod hdl (polyDecodable_prod hdl
        (polyDecodable_prod hdl (polyDecodable_prod hdl hdn)))))))
      (polyDecodable_prod hdm (polyDecodable_prod hdm (polyDecodable_prod hdn (polyDecodable_prod
        hdn (polyDecodable_prod hdn (polyDecodable_prod hdn (polyDecodable_prod hdn hdn)))))))
  exact (PolyTime.comp2 (PolyTime.fst.comp StreamScan.polyDelimit) PolyTime.snd
    PolyTime.append).comp (PolyRaw.decodeElim hc hd polyCheck false)

private theorem verify_eq (x w : List Bool) :
    verify (x, w) = (bitDecode (α := RubiksSquareInstance) x).elim false fun i =>
      (bitDecode (α := Certificate) w).elim false fun c => check (i, c) := by
  rw [verify, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some]
  cases bitDecode (α := RubiksSquareInstance) x <;> cases bitDecode (α := Certificate) w <;> rfl

/-- **RUBIK'S SQUARE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem rubiksSquare_mem_NP :
    rubiksSquareDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨.C 4 * (.C 4096 * (.X * .X) + .C 2 * .X) * (.C 2 * .X + .C 7) + .C 40, verify,
    polyVerify, fun x => ?_⟩
  simp only [verify_eq]
  cases hx : bitDecode (α := RubiksSquareInstance) x with
  | none => simp [rubiksSquareDec, hx]
  | some i =>
    simp only [rubiksSquareDec, hx, decide_eq_true_eq, Option.elim_some]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := check_complete hw hf
      refine ⟨bitEncode c, hl.trans ?_, by rw [bitDecode_bitEncode]; exact hc⟩
      have hn : i.1 ≤ x.length := hw.2.1 ▸ decoded_middle_list_length_le hx
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      gcongr
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [hw] at hv
      | some c => exact check_sound (by simpa [hw] using hv)

end MetaMathlibExt.Complexity.NPComplete.RubiksSquare
