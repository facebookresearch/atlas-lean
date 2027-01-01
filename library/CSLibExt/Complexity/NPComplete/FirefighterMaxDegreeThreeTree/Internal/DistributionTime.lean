/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree.Internal.ForestTime
import Mathlib.Tactic.Linarith

/-! # Polynomial time for the distribution tree and its parent list -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree.Construction.Raw

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.DenseSAT
open Construction.Tree

abbrev Buffer := Bool × Word × Grove

def buffer (s : Buffer) (a : Word) : Buffer :=
  if s.1 then (false, [], s.2.2 ++ [join s.2.1 a]) else (true, a, s.2.2)

def flush (s : Buffer) := if s.1 then s.2.2 ++ [join s.2.1 []] else s.2.2

def combineAll : Grove → Grove
  | [] => []
  | [a] => [join a []]
  | a :: b :: ts => join a b :: combineAll ts

theorem buffer_eq (xs acc : Grove) :
    flush (xs.foldl buffer (false, [], acc)) = acc ++ combineAll xs := by
  induction xs using combineAll.induct generalizing acc with
  | case1 => simp [flush, combineAll]
  | case2 a => rfl
  | case3 a b ts ih =>
    change flush (ts.foldl buffer (false, [], acc ++ [join a b])) = _
    rw [ih, combineAll, List.append_assoc, List.singleton_append]

theorem poly_combine : PolyRaw combineAll := by
  have h : PolyRaw (fun x : Buffer × Word => buffer x.1 x.2) := by
    have a : PolyRaw (fun x : Buffer × Word => x.1.2.1) := PolyRaw.fst.comp PolyRaw.snd_fst
    have b : PolyRaw (fun x : Buffer × Word => x.1.2.2) := PolyRaw.fst.comp PolyRaw.snd_snd
    exact (PolyRaw.fst.comp PolyRaw.fst).ite ((PolyRaw.const false).pair
      (PolyRaw.nil.pair (b.append (pjoin a PolyRaw.snd).singleton)))
      ((PolyRaw.const true).pair (PolyRaw.snd.pair b))
  have hl := fold h (fun x => bits x.2.1) (by rintro ⟨p, a, b⟩; simp only [bits_pair]; omega)
    (by
      rintro ⟨p, a, b⟩ c
      have := join_bits a c
      have := len_le a
      cases p <;> simp only [buffer, Bool.false_eq_true, ↓reduceIte, bits_pair, bits_append,
        bits_nil, bits_bool, bits_cons] <;> omega)
  have hf : PolyRaw flush := PolyRaw.fst.ite (PolyRaw.snd_snd.append
    (pjoin PolyRaw.snd_fst PolyRaw.nil).singleton) PolyRaw.snd_snd
  refine ((((PolyRaw.const (false, [], [])).pair PolyRaw.id).comp hl).comp hf).congr ?_
  intro a; exact buffer_eq a []

theorem combine_eq (ts : List Tree) : combineAll (grove ts) = grove (pairUp ts) := by
  induction ts using pairUp.induct with
  | case1 => rfl
  | case2 a => rfl
  | case3 a b ts ih =>
    change combineAll (rep a :: rep b :: grove ts) = rep (fork a b) :: grove (pairUp ts)
    rw [combineAll, ih, rep_fork]

theorem combine_bound (ts : Grove) :
    (combineAll ts).length = (ts.length + 1)/2 ∧ bits (combineAll ts) ≤ 4 * bits ts := by
  induction ts using combineAll.induct with
  | case1 => simp [combineAll]
  | case2 a =>
    have := join_bits a []
    have := len_le a
    constructor
    · simp [combineAll]
    · simp only [combineAll, bits_cons, bits_nil] at *; omega
  | case3 a b ts ih =>
    have := join_bits a b
    have := len_le a
    simp only [combineAll, bits_cons, List.length_cons]; omega

abbrev Store := Bell × Grove

def store (x : Row) : Store := (bell x.1, grove x.2)

def turn (x : Store) : Store :=
  if 2 < x.2.length then (ringBell x.1.1 x.1, combineAll (x.1.1 :: x.2)) else x

theorem poly_turn : PolyRaw turn := by
  have a : PolyRaw (fun x : Store => x.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have hl : PolyRaw (fun x : Store => x.2.length) := PolyRaw.snd.comp PolyRaw.length
  refine (PolyRaw.ite (((PolyRaw.const 2).pair hl).comp PolyRaw.natLt)
    ((pbell a PolyRaw.fst).pair ((a.cons PolyRaw.snd).comp poly_combine)) PolyRaw.id).congr ?_
  intro x; simp [turn]

theorem turn_eq (x : Row) : turn (store x) = store (roll x) := by
  rcases x with ⟨q, ts⟩
  have he : (grove ts).length = ts.length := List.length_map rep
  simp only [turn, store, he, roll, not_le, ← ite_not (ts.length ≤ 2)]
  by_cases ht : ts.length ≤ 2
  · simp [Nat.not_lt.mpr ht]
  · have h : 2 < ts.length := by omega
    simp only [h, ↓reduceIte, bell_fork]
    exact congrArg (Prod.mk _) (combine_eq (q :: ts))

def scale (x : Store) := max 1 (2 * (x.2.length - 2))

theorem turn_bound (x : Store) : bits (turn x) * scale (turn x) ^ 5 ≤ bits x * scale x ^ 5 := by
  obtain ⟨⟨a, b⟩, ts⟩ := x
  unfold turn
  dsimp only
  split
  · obtain ⟨hl, hb⟩ := combine_bound (a :: ts)
    have hj := join_bits a a
    have ha := len_le a
    have ht : bits (ringBell a (a, b), combineAll (a :: ts)) ≤ 32 * bits ((a, b), ts) := by
      simp only [ringBell, bits_pair, bits_append, zeros_bits, join_len, bits_cons] at hb ⊢
      omega
    have hs : 2 * scale (ringBell a (a, b), combineAll (a :: ts)) ≤ scale ((a, b), ts) := by
      simp only [scale, List.length_cons] at hl ⊢; omega
    have he := Nat.pow_le_pow_left hs 5
    rw [mul_pow] at he
    apply (Nat.mul_le_mul_right _ ht).trans
    rw [Nat.mul_comm 32, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ he
  · exact le_rfl

theorem poly_turns : PolyRaw (fun p : Store × Word => p.2.foldl (fun x _ => turn x) p.1) := by
  refine PolyRaw.foldl (f := fun p : Store × ℕ => turn p.1) (PolyRaw.fst.comp poly_turn)
    (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1) ^ 5) ?_
  intro x l
  have h (z : Store) :
      let y := l.foldl (fun a _ => turn a) z
      bits y * scale y ^ 5 ≤ bits z * scale z ^ 5 := by
    induction l generalizing z with
    | nil => exact le_rfl
    | cons a l ih => exact (ih (turn z)).trans (turn_bound z)
  let y := l.foldl (fun a _ => turn a) x
  have ha : 1 ≤ scale y := le_max_left _ _
  change bits y ≤ Polynomial.eval (bits (x, l)) _
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_one, bits_pair]
  have hl : x.2.length ≤ bits x := by
    have := len_le x.2
    rw [show bits x = 2 * bits x.1 + 1 + bits x.2 by exact bits_pair _ _]; omega
  have hh : scale x ≤ 2 * (2 * bits x + 1 + bits l) + 1 := by unfold scale; omega
  have hp := Nat.pow_le_pow_left ha 5
  rw [one_pow] at hp
  exact (Nat.le_mul_of_pos_right _ hp).trans ((h x).trans (Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_left hh 5)))

theorem turns_eq (x : Row) (l : Word) :
    l.foldl (fun y _ => turn y) (store x) = store (compress l.length x) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, turn_eq, ih, List.length_cons]
    exact congrArg store (Function.iterate_succ_apply _ _ _).symm

theorem poly_row : PolyRaw (fun w => store (reduceRow w)) := by
  have hn : PolyRaw (fun w : List Bool => zeros w.length) := pzero PolyRaw.id
  have hb := pmain (pzero poly_form) hn
  have hf := pforest poly_form hn
  have hi := (pbell (hb.comp PolyRaw.fst) hb).pair
    (map hf (g := fun _ x => 0 :: x) ((PolyRaw.const 0).cons PolyRaw.snd))
  refine ((hi.pair (pzero hf)).comp poly_turns).congr ?_
  intro w
  dsimp only
  rw [show (form (decodeCNF w)).length = (decodeCNF w).length by simp [form], mainRep_eq,
    forestRep_eq]
  let ts := forest (decodeCNF w) w.length
  let q := mainClock (decodeCNF w).length w.length
  have he : store (initial q ts) =
      (ringBell (bell q).1 (bell q), (grove ts).map (fun x => 0 :: x)) := by
    simp only [store, initial, bell_fork, grove, List.map_map]; rfl
  change (zeros (grove ts).length).foldl (fun y _ => turn y)
    (ringBell (bell q).1 (bell q), (grove ts).map (fun x => 0 :: x)) = _
  rw [← he, turns_eq, zeros_len, show (grove ts).length = ts.length from List.length_map rep]
  rfl

/-! ### Parent list -/

def chainCodes (ts : Grove) := ts.foldl (fun l t => l ++ tag l.length t) []

theorem codes_eq (ts : List Tree) (l : Word) :
    (grove ts).foldl (fun acc t => acc ++ tag acc.length t) l = l ++ codes ts l.length := by
  induction ts generalizing l with
  | nil => simp [grove, codes]
  | cons t ts ih =>
    change (grove ts).foldl _ (l ++ tag l.length (rep t)) = _
    rw [tag_rep, ih, List.length_append, code_length, codes, List.append_assoc]

theorem bits_tag (k : ℕ) (a : Word) : bits (tag k a) ≤ bits a + 2 * k := by
  have : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  cases a <;> simp only [tag, bits_cons, bits_nat] <;> omega

theorem poly_chain : PolyRaw chainCodes := by
  have hl : PolyRaw (fun p : Word × Word => p.1.length) := PolyRaw.fst.comp PolyRaw.length
  have h := fold (f := fun p : Word × Word => p.1 ++ tag p.1.length p.2)
    (PolyRaw.fst.append (ptag hl PolyRaw.snd)) List.length len_le (by
      intro a b; have := len_le b; have := bits_tag a.length b
      simp only [List.length_append, tag_len, bits_append]; omega)
  exact (PolyRaw.nil.pair PolyRaw.id).comp h

theorem output : PolyRaw (fun w =>
    (codes ((reduceRow w).1 :: (reduceRow w).2) 0, budget (reduceRow w).1)) := by
  have hx := poly_row
  have hl := (((hx.comp PolyRaw.fst).comp PolyRaw.fst).cons (hx.comp PolyRaw.snd)).comp poly_chain
  have hb := ((hx.comp PolyRaw.fst).comp PolyRaw.snd).comp PolyRaw.length
  refine (hl.pair hb).congr ?_
  intro w
  let x := reduceRow w
  exact Prod.ext (codes_eq (x.1 :: x.2) []) (zeros_len _)

end MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree.Construction.Raw
