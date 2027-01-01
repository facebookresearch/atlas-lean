/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Compiler
import Mathlib.Data.List.Perm.Basic

/-!
# Two-lane blocks in a wider sheet

A seven-column lane uses its first two tracks for the two copies of the bit. Two such
lanes give the width needed by the accumulator program. Surrounding lanes run straight
through every row of the block.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Logic

private theorem row_width {r : Row} {w e : Port} {a b : Stripe}
    (h : (e, b) ∈ row r w a) : a.length = r.length ∧ b.length = r.length := by
  induction r generalizing a b w e with
  | nil =>
    cases a with
    | nil => simp [row] at h; simp [h.2.symm]
    | cons => simp [row] at h
  | cons t r ih =>
    cases a with
    | nil => simp [row] at h
    | cons x xs =>
      rw [row] at h
      obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp h
      split at hp
      · obtain ⟨⟨q, ys⟩, hq, heq⟩ := List.mem_map.mp hp
        have hb : p.s :: ys = b := congrArg Prod.snd heq
        subst b
        obtain ⟨h₁, h₂⟩ := ih hq
        simp only [List.length_cons, h₁, h₂, and_self]
      · contradiction

private theorem blocked (v : Bool) (y : Stripe) :
    y ≠ [] → row (relay (mask y)) (some v) y = [] := by
  intro h
  rcases y with _ | ⟨_ | x, ys⟩
  · contradiction
  · rfl
  · rfl

private theorem surround (r : Row) (a x y : Stripe) (h : a.length = r.length) :
    closed (relay (mask x) ++ r ++ relay (mask y)) (x ++ a ++ y) =
      (closed r a).map (fun b => x ++ b ++ y) := by
  have hl : x.length = (relay (mask x)).length := by simp [relay, mask]
  have ht : (x ++ a).length = (relay (mask x) ++ r).length := by
    rw [List.length_append, List.length_append, hl, h]
  rw [closed, closed, row_append _ _ _ _ _ ht, row_append _ _ _ _ _ hl, row_relay,
    List.flatMap_singleton, List.flatMap_map, List.flatMap_assoc, List.map_flatMap]
  refine List.flatMap_congr fun ⟨e, b⟩ _ => ?_
  cases e with
  | none => simp [row_relay]
  | some v =>
    by_cases hy : y = []
    · subst y; rfl
    simp only [blocked v y hy]
    rfl

private theorem padded_sweep (S : Sheet) (w : ℕ) (hs : Rect w S)
    (a x y : Stripe) (ha : a.length = w) :
    sweep (S.map fun r => relay (mask x) ++ r ++ relay (mask y)) (x ++ a ++ y) =
      (sweep S a).map (fun b => x ++ b ++ y) := by
  induction S generalizing a with
  | nil => rfl
  | cons r S ih =>
    have hr := hs r List.mem_cons_self
    rw [List.map_cons, sweep, surround r a x y (ha.trans hr.symm), List.flatMap_map,
      sweep, List.map_flatMap]
    refine List.flatMap_congr fun b hb => ?_
    apply ih (fun t ht => hs t (List.mem_cons_of_mem _ ht))
    obtain ⟨⟨e, c⟩, he, hc⟩ := List.mem_flatMap.mp hb
    split at hc
    · have heq : b = c := List.mem_singleton.mp hc
      exact heq ▸ (row_width he).2.trans hr
    · contradiction

/-- Represent one bit by two live copies followed by five absent ports. -/
def line (x : Bool) : Stripe := pack 7 (lane x)

/-- Concatenate the seven-port representations of the bits of a word. -/
def encode (x : Word) : Stripe := x.flatMap line

/-- A row of `n` seven-column relays, each carrying the first two tracks. -/
def rails (n : ℕ) : Row := (List.replicate n (relay (packed 7 2))).flatten

/-- Surround each row of a sheet by `l` relay lanes on the left and `r` on the right. -/
def stage (l r : ℕ) (S : Sheet) : Sheet := S.map fun t => rails l ++ t ++ rails r

/-- Each bit occupies seven tracks, by `List.length_flatMap` and `List.sum_replicate_nat`. -/
@[simp] private theorem encode_length (x : Word) : (encode x).length = 7 * x.length := by
  rw [encode, List.length_flatMap, show (fun b => (line b).length) = (fun _ => 7) from rfl,
    List.map_const', List.sum_replicate_nat, Nat.mul_comm]

private theorem rails_mask (x : Word) : relay (mask (encode x)) = rails x.length := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [encode, List.flatMap_cons, ← encode, mask, List.map_append, ← mask,
      ← mask, line, mask_pack, List.length_cons]
    simp only [relay, List.map_append, rails, List.replicate_succ, List.flatten_cons] at ih ⊢
    rw [ih]
    rfl

private theorem rails_length (n : ℕ) : (rails n).length = 7 * n := by
  have h := rails_mask (List.replicate n false)
  rw [List.length_replicate] at h
  rw [← h, relay, List.length_map, mask, List.length_map, encode_length, List.length_replicate]

/-- For a sheet of width `w`, adding `l` and `r` relay lanes gives width `7 * l + w + 7 * r`. -/
theorem stage_width {S : Sheet} {w : ℕ} (h : Rect w S) (l r : ℕ) :
    Rect (7 * l + w + 7 * r) (stage l r S) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  rw [List.length_append, List.length_append, h _ hu, rails_length, rails_length]

/-- If all rows and the central input stripe have width `w`, adding relay lanes for the two
flanking words pads each sweep result with their unchanged encodings. -/
theorem stage_sweep {S : Sheet} {w : ℕ} (h : Rect w S) (x y : Word)
    (a : Stripe) (ha : a.length = w) :
    sweep (stage x.length y.length S) (encode x ++ a ++ encode y) =
      (sweep S a).map (fun b => encode x ++ b ++ encode y) := by
  rw [stage, ← rails_mask, ← rails_mask, padded_sweep S w h a _ _ ha]

/-- Positive and negative occurrence bits for one variable in a clause. -/
abbrev Flag := Bool × Bool

/-- Disjoin the accumulator with `x` for a positive flag, with its complement for a negative
flag alone, or with false for neither flag. -/
def update (f : Flag) (a x : Bool) := a || (if f.1 then x else f.2 && !x)

/-- For each pair of incidence flags there is a fixed sheet of width fourteen. On the
encoded lanes `a, x`, the only output is the encoding of `x, update f a x`. -/
theorem exists_tile (f : Flag) : ∃ S : Sheet, Rect 14 S ∧ ∀ a x,
    sweep S (encode [a, x]) = [encode [x, update f a x]] := by
  let m := packed 7 2 ++ packed 7 2
  have hm : m.Perm (packed 14 4) := perm_packed (by decide) (by decide)
  obtain ⟨P, hP, hp⟩ := route hm
  obtain ⟨Q, hQ, hq⟩ := route hm.symm
  obtain ⟨S, hS, hs⟩ := compile (tile_spec f.1 f.2).1
  have hin (a x : Bool) : mask (encode [a, x]) = m := rfl
  have hout (a x : Bool) : mask (pack 14 (lane a ++ lane x)) = packed 14 4 := rfl
  have hbits (a x : Bool) : bits (encode [a, x]) = bits (pack 14 (lane a ++ lane x)) := rfl
  refine ⟨P ++ S ++ Q, ?_, fun a x => ?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with h | h
    · exact (List.mem_append.mp h).elim (hP r) (hS r)
    · exact hQ r h
  · have ht := hs (lane a ++ lane x) rfl
    rw [(tile_spec f.1 f.2).2 a x, List.map_singleton] at ht
    rw [sweep_append, sweep_append, hp _ _ (hin a x) (hout a x) (hbits a x),
      List.flatMap_singleton, ht.eq_singleton, List.flatMap_singleton]
    exact hq _ _ (hout x (update f a x)) (hin _ _) (hbits _ _).symm

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Logic
