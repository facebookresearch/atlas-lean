/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CircuitSatDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# 3SAT reduces to CIRCUIT SAT

This module proves `sat3Dec_polyManyOneRed_circuitSat`: 3SAT reduces to CIRCUIT SAT.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CircuitSat

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.DenseSAT Cslib.Complexity.PolynomialEncoding

/-! ### The circuit of a dense formula -/

-- 3SAT reduces to dense CNF-SAT by the Cook-Levin theorem for dense CNF-SAT, so it suffices to
-- reduce dense CNF-SAT to CIRCUIT SAT. The circuit reads the formula bits two at a time, as
-- `decodeAux` does, with one record `(b₀, b₁, j, c)` for each complete pair `b₀ b₁`: `j` is the
-- position of the slot in its clause, and the gates of the pair follow the gates up to `c + 1`.
private def records : List Bool → ℕ → ℕ → List (Bool × Bool × ℕ × ℕ)
  | b₀ :: b₁ :: r, j, c => (b₀, b₁, j, c) :: records r (if !b₀ && !b₁ then 0 else j + 1) (c + 3)
  | _, _, _ => []

-- The three gates of a pair, at indices `c + 2`, `c + 3` and `c + 4`: the literal of the slot
-- (false when the slot is empty or the pair ends the clause), the disjunction of the literals of
-- the current clause so far, and the conjunction of the finished clauses. The previous two running
-- values are at indices `c` and `c + 1`. The pair `00` ends a clause: the disjunction restarts
-- from false and the conjunction takes in the finished clause.
private def block (r : Bool × Bool × ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
  [if r.1 then (if r.2.1 then (2, r.2.2.1, 0) else (3, r.2.2.1, 0)) else (5, 0, 0),
    if !r.1 && !r.2.1 then (5, 0, 0) else (1, r.2.2.2, r.2.2.2 + 2),
    if !r.1 && !r.2.1 then (0, r.2.2.2 + 1, r.2.2.2) else (0, r.2.2.2 + 1, r.2.2.2 + 1)]

-- The circuit of the formula bits `w`, with one variable for each bit of `w`, which bounds the
-- slot positions: the constants false and true, then the blocks of the pairs. A trailing
-- unterminated clause and a dangling bit only change running values that the last conjunction
-- does not use, so the last gate holds the conjunction of the finished clauses.
private def circuitOf (w : List Bool) : CircuitSatInstance :=
  (w.length, (5, 0, 0) :: (4, 0, 0) :: (records w 0 w.length).flatMap block)

/-! ### Evaluation -/

-- Evaluation of further gates after the values `vals`.
private def run (a vals : List Bool) (gs : List (ℕ × ℕ × ℕ)) : List Bool :=
  gs.foldl (fun vals gate => vals ++ [GateValue a vals gate]) vals

private theorem run_block {a vals : List Bool} {k j : ℕ} (b₀ b₁ : Bool) (ha : j < a.length)
    (hv : vals.length = 3 * k + 2) :
    run a vals (block (b₀, b₁, j, a.length + 3 * k)) = vals ++
      [if b₀ then (if b₁ then !a[j] else a[j]) else false,
        if !b₀ && !b₁ then false
          else vals.getD (3 * k) false || (if b₀ then (if b₁ then !a[j] else a[j]) else false),
        if !b₀ && !b₁ then vals.getD (3 * k + 1) false && vals.getD (3 * k) false
          else vals.getD (3 * k + 1) false && vals.getD (3 * k + 1) false] := by
  have n₀ : ¬ a.length + 3 * k < a.length := by omega
  have n₁ : ¬ a.length + 3 * k + 1 < a.length := by omega
  have n₂ : ¬ a.length + 3 * k + 2 < a.length := by omega
  have l₀ : 3 * k < vals.length := by omega
  cases b₀ <;> cases b₁ <;>
    simp [run, block, GateValue, CircuitRef, hv, n₀, n₁, n₂, ha,
      show a.length + 3 * k + 2 - a.length = 3 * k + 2 by omega,
      show a.length + 3 * k + 1 - a.length = 3 * k + 1 by omega,
      show a.length + 3 * k - a.length = 3 * k by omega,
      List.getElem?_append_left l₀]

-- After the blocks of the remaining pairs `r`, the last value is the conjunction of the finished
-- clauses so far with the scan `evalIdx` of `r`, started from the running disjunction.
private theorem run_records (a : List Bool) : ∀ (r : List Bool) (j c k : ℕ) (vals : List Bool),
    c = a.length + 3 * k → j + r.length ≤ a.length → vals.length = 3 * k + 2 →
    (run a vals ((records r j c).flatMap block)).getLast? =
      some (vals.getD (3 * k + 1) false && evalIdx r a j (vals.getD (3 * k) false)) := by
  intro r j c
  induction r, j, c using records.induct with
  | case1 b₀ b₁ r j c ih =>
    intro k vals hc hj hv
    subst hc
    simp only [List.length_cons] at hj
    have hjl : j < a.length := by omega
    rw [records, List.flatMap_cons, run, List.foldl_append, ← run, ← run,
      run_block b₀ b₁ hjl hv]
    rw [ih (k + 1) _ (by ring) (by split_ifs <;> omega) (by simp [hv]; ring)]
    have e₁ (u v t : Bool) : (vals ++ [u, v, t]).getD (3 * (k + 1) + 1) false = t := by
      rw [List.getD_append_right _ _ _ _ (by omega), hv]
      simp [show 3 * (k + 1) + 1 - (3 * k + 2) = 2 by omega]
    have e₀ (u v t : Bool) : (vals ++ [u, v, t]).getD (3 * (k + 1)) false = v := by
      rw [List.getD_append_right _ _ _ _ (by omega), hv]
      simp [show 3 * (k + 1) - (3 * k + 2) = 1 by omega]
    rw [e₁, e₀]
    have hget : a[j]? = some a[j] := List.getElem?_eq_getElem hjl
    cases b₀ <;> cases b₁ <;> cases h : a[j] <;> simp [evalIdx, hget, h, Bool.and_assoc]
  | case2 r j c h =>
    intro k vals hc hj hv
    have hr : records r j c = [] := by
      match r, h with
      | [], _ => rfl
      | [_], _ => rfl
      | b₀ :: b₁ :: r, h => exact absurd rfl (h b₀ b₁ r)
    have he : evalIdx r a j (vals.getD (3 * k) false) = true := by
      match r, h with
      | [], _ => simp [evalIdx]
      | [_], _ => simp [evalIdx]
      | b₀ :: b₁ :: r, h => exact absurd rfl (h b₀ b₁ r)
    rw [hr, he, List.flatMap_nil]
    simp [run, List.getLast?_eq_getElem?, hv, List.getD_eq_getElem?_getD]

private theorem getLast_circuitOf (w a : List Bool) (ha : a.length = w.length) :
    (EvalCircuit a (circuitOf w).2).getLast? = some (evalIdx w a 0 false) := by
  have h := run_records a w 0 w.length 0 [false, true] (by simp [ha]) (by simp [ha]) rfl
  have he : EvalCircuit a (circuitOf w).2 =
      run a [false, true] ((records w 0 w.length).flatMap block) := by
    simp [EvalCircuit, circuitOf, run, GateValue]
  rw [he, h]
  simp

/-! ### The map preserves the answer -/

private theorem feasible_iff (w : List Bool) : CircuitSatFeasible (circuitOf w) ↔ SAT w := by
  have hnil (a : List Bool) : (false = true ↔ clauseSat ([] : Clause).reverse a) := by
    simp [clauseSat_nil]
  constructor
  · rintro ⟨a, ha, he⟩
    rw [getLast_circuitOf w a ha] at he
    exact ⟨a, (evalIdx_iff w [] a false (hnil a)).mp (Option.some.inj he)⟩
  · rintro ⟨a, ha⟩
    let a' := a.take w.length ++ List.replicate (w.length - (a.take w.length).length) false
    have hlen : a'.length = w.length := by simp [a']
    have hsat : cnfSat (decodeCNF w) a' := by
      intro c hc
      obtain ⟨j, b, hj, hb⟩ := ha c hc
      have hcl := length_le_of_mem_decodeAux w [] c hc
      have hjc := (List.getElem?_eq_some_iff.1 hj).1
      have hja := (List.getElem?_eq_some_iff.1 hb).1
      simp only [List.length_nil, Nat.zero_add] at hcl
      refine ⟨j, b, hj, ?_⟩
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega), hb]
    refine ⟨a', hlen, ?_⟩
    rw [getLast_circuitOf w a' hlen]
    exact congrArg some ((evalIdx_iff w [] a' false (hnil a')).mpr hsat)

private theorem records_get : ∀ (r : List Bool) (j c k : ℕ) (x : Bool × Bool × ℕ × ℕ),
    (records r j c)[k]? = some x → x.2.2.2 = c + 3 * k ∧ x.2.2.1 + 2 ≤ j + r.length := by
  intro r j c
  induction r, j, c using records.induct with
  | case1 b₀ b₁ r j c ih =>
    intro k x hx
    cases k with
    | zero =>
      simp only [records, List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      simp
    | succ k =>
      simp only [records, List.getElem?_cons_succ] at hx
      obtain ⟨h₁, h₂⟩ := ih k x hx
      refine ⟨by rw [h₁]; ring, ?_⟩
      simp only [List.length_cons]
      split_ifs at h₂ <;> omega
  | case2 r j c h =>
    intro k x hx
    have hr : records r j c = [] := by
      match r, h with
      | [], _ => rfl
      | [_], _ => rfl
      | b₀ :: b₁ :: r, h => exact absurd rfl (h b₀ b₁ r)
    simp [hr] at hx

private theorem flatMap_block_get : ∀ (rs : List (Bool × Bool × ℕ × ℕ)) (q : ℕ)
    (g : ℕ × ℕ × ℕ), (rs.flatMap block)[q]? = some g →
      ∃ x, rs[q / 3]? = some x ∧ (block x)[q % 3]? = some g := by
  intro rs
  induction rs with
  | nil => simp
  | cons x rs ih =>
    intro q g hg
    have hlen : (block x).length = 3 := rfl
    rw [List.flatMap_cons] at hg
    by_cases hq : q < 3
    · rw [List.getElem?_append_left (by omega)] at hg
      exact ⟨x, by simp [Nat.div_eq_of_lt hq], by rwa [Nat.mod_eq_of_lt hq]⟩
    · rw [List.getElem?_append_right (by omega), hlen] at hg
      obtain ⟨y, hy, hy'⟩ := ih (q - 3) g hg
      refine ⟨y, ?_, ?_⟩
      · rw [show q / 3 = (q - 3) / 3 + 1 by omega, List.getElem?_cons_succ]
        exact hy
      · rwa [show q % 3 = (q - 3) % 3 by omega]

private theorem wellFormed_circuitOf (w : List Bool) : WellFormed (circuitOf w) := by
  rintro ⟨g, p⟩ hp
  rw [List.mem_zipIdx_iff_getElem?] at hp
  match p, hp with
  | 0, hp =>
    simp only [circuitOf, List.getElem?_cons_zero, Option.some.injEq] at hp
    subst hp
    simp
  | 1, hp =>
    simp only [circuitOf, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hp
    subst hp
    simp
  | q + 2, hp =>
    simp only [circuitOf, List.getElem?_cons_succ] at hp
    obtain ⟨⟨b₀, b₁, j, c⟩, hx, hg⟩ := flatMap_block_get _ q g hp
    obtain ⟨h₁, h₂⟩ := records_get w 0 w.length (q / 3) _ hx
    simp only at h₁ h₂
    subst h₁
    have hq := Nat.div_add_mod q 3
    have hm : q % 3 < 3 := Nat.mod_lt _ (by norm_num)
    obtain ⟨o, u, v⟩ := g
    dsimp only [circuitOf]
    interval_cases hr : q % 3 <;> cases b₀ <;> cases b₁ <;>
      simp only [block, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hg <;>
      obtain ⟨rfl, rfl, rfl⟩ := hg <;> omega

/-! ### Polynomial time -/

-- The state of the left fold that writes the records: the slot position, the index `c`, whether
-- the first bit of a pair is pending, that bit, and the records so far.
private abbrev State := ℕ × ℕ × Bool × Bool × List (Bool × Bool × ℕ × ℕ)

-- One bit of the fold: the first bit of a pair is kept, and the second writes its record.
private def step (x : State × Bool) : State :=
  if x.1.2.2.1 then
    (if !x.1.2.2.2.1 && !x.2 then 0 else x.1.1 + 1, x.1.2.1 + 3, false, false,
      x.1.2.2.2.2 ++ [(x.1.2.2.2.1, x.2, x.1.1, x.1.2.1)])
  else (x.1.1, x.1.2.1, true, x.2, x.1.2.2.2.2)

private theorem foldl_step : ∀ (r : List Bool) (j c : ℕ) (acc : List (Bool × Bool × ℕ × ℕ)),
    (r.foldl (fun s b => step (s, b)) (j, c, false, false, acc)).2.2.2.2 =
      acc ++ records r j c := by
  intro r j c
  induction r, j, c using records.induct with
  | case1 b₀ b₁ r j c ih =>
    intro acc
    have h₂ : step (step ((j, c, false, false, acc), b₀), b₁) =
        ((if !b₀ && !b₁ then 0 else j + 1, c + 3, false, false, acc ++ [(b₀, b₁, j, c)]) :
          State) := rfl
    rw [List.foldl_cons, List.foldl_cons, h₂, ih, records, List.append_assoc,
      List.singleton_append]
  | case2 r j c h =>
    intro acc
    match r, h with
    | [], _ => simp [records]
    | [_], _ => simp [step, records]
    | b₀ :: b₁ :: r, h => exact absurd rfl (h b₀ b₁ r)

private theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b := by
  rw [Nat.size_le, pow_add]
  have h₁ := Nat.lt_size_self a
  have h₂ : b < 2 ^ b := Nat.lt_two_pow_self
  have h₃ : 1 ≤ 2 ^ a.size := Nat.one_le_two_pow
  nlinarith

private theorem length_encode_state (s : State) :
    (bitEncode s).length = 2 * s.1.size + 2 * s.2.1.size + 8 + (bitEncode s.2.2.2.2).length := by
  obtain ⟨j, c, p, b, acc⟩ := s
  simp only [PolyRaw.encode_pair, PolyRaw.encode_bool, PolyRaw.encode_nat, List.length_append,
    length_delimit, BinaryNatEncoding.length_encodeNat, List.length_singleton]
  omega

private theorem length_encode_record (x : Bool × Bool × ℕ × ℕ) :
    (bitEncode x).length = 7 + 2 * x.2.2.1.size + x.2.2.2.size := by
  obtain ⟨b₀, b₁, j, c⟩ := x
  simp only [PolyRaw.encode_pair, PolyRaw.encode_bool, PolyRaw.encode_nat, List.length_append,
    length_delimit, BinaryNatEncoding.length_encodeNat, List.length_singleton]
  omega

private theorem length_encode_snoc (acc : List (Bool × Bool × ℕ × ℕ)) (x : Bool × Bool × ℕ × ℕ) :
    (bitEncode (acc ++ [x])).length = (bitEncode acc).length + 2 * (bitEncode x).length + 1 := by
  rw [PolyRaw.encode_append, PolyRaw.encode_cons, PolyRaw.encode_nil]
  simp [length_delimit]
  omega

private theorem step_bound (s : State) (b : Bool) :
    (step (s, b)).1.size + (step (s, b)).2.1.size ≤ s.1.size + s.2.1.size + 4 ∧
      (bitEncode (step (s, b))).length ≤
        (bitEncode s).length + 4 * (s.1.size + s.2.1.size) + 30 := by
  obtain ⟨j, c, p, b₀, acc⟩ := s
  have hj := size_add_le j 1
  have hc := size_add_le c 3
  have h₀ : (0 : ℕ).size = 0 := Nat.size_zero
  cases p
  · have e : step ((j, c, false, b₀, acc), b) = ((j, c, true, b, acc) : State) := rfl
    rw [e, length_encode_state, length_encode_state]
    dsimp only
    omega
  · have e : step ((j, c, true, b₀, acc), b) =
        ((if !b₀ && !b then 0 else j + 1, c + 3, false, false, acc ++ [(b₀, b, j, c)]) : State) :=
      rfl
    rw [e, length_encode_state, length_encode_state]
    dsimp only
    rw [length_encode_snoc, length_encode_record]
    dsimp only
    split_ifs <;> omega

private theorem fold_bound : ∀ (l : List Bool) (s : State),
    (l.foldl (fun s b => step (s, b)) s).1.size + (l.foldl (fun s b => step (s, b)) s).2.1.size ≤
        s.1.size + s.2.1.size + 4 * l.length ∧
      (bitEncode (l.foldl (fun s b => step (s, b)) s)).length ≤
        (bitEncode s).length + l.length * (4 * (s.1.size + s.2.1.size) + 16 * l.length + 30) := by
  intro l
  induction l with
  | nil => intro s; simp
  | cons b l ih =>
    intro s
    obtain ⟨h₁, h₂⟩ := step_bound s b
    obtain ⟨i₁, i₂⟩ := ih (step (s, b))
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨by omega, ?_⟩
    have hm := Nat.mul_le_mul_left l.length h₁
    nlinarith

private theorem fold_poly (s : State) (l : List Bool) :
    (bitEncode (l.foldl (fun s b => step (s, b)) s)).length ≤
      (Polynomial.C 20 * Polynomial.X ^ 2 + Polynomial.C 31 * Polynomial.X : Polynomial ℕ).eval
        (bitEncode (s, l)).length := by
  obtain ⟨-, h⟩ := fold_bound l s
  have hx : (bitEncode (s, l)).length = 2 * (bitEncode s).length + 1 + (bitEncode l).length := by
    rw [PolyRaw.encode_pair]
    simp [length_delimit]
  have hJ : s.1.size + s.2.1.size ≤ (bitEncode s).length := by
    rw [length_encode_state]
    omega
  have hL : l.length ≤ (bitEncode l).length := PolyRaw.length_le_encode_list l
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X]
  rw [hx]
  set x := 2 * (bitEncode s).length + 1 + (bitEncode l).length
  have hLx : l.length ≤ x := by omega
  have hJx : s.1.size + s.2.1.size ≤ x := by omega
  have hAx : (bitEncode s).length ≤ x := by omega
  have m₁ := Nat.mul_le_mul hLx hJx
  have m₂ := Nat.mul_le_mul hLx hLx
  nlinarith

private theorem polyStep : PolyRaw step := by
  have hj : PolyRaw (fun x : State × Bool => x.1.1) := PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have h₁ : PolyRaw (fun x : State × Bool => x.1.2) := PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have h₂ : PolyRaw (fun x : State × Bool => x.1.2.2) := PolyRaw.comp h₁ PolyRaw.snd
  have h₃ : PolyRaw (fun x : State × Bool => x.1.2.2.2) := PolyRaw.comp h₂ PolyRaw.snd
  have hc : PolyRaw (fun x : State × Bool => x.1.2.1) := PolyRaw.comp h₁ PolyRaw.fst
  have hp : PolyRaw (fun x : State × Bool => x.1.2.2.1) := PolyRaw.comp h₂ PolyRaw.fst
  have hb₀ : PolyRaw (fun x : State × Bool => x.1.2.2.2.1) := PolyRaw.comp h₃ PolyRaw.fst
  have hacc : PolyRaw (fun x : State × Bool => x.1.2.2.2.2) := PolyRaw.comp h₃ PolyRaw.snd
  have hb : PolyRaw (fun x : State × Bool => x.2) := PolyRaw.snd
  have hend : PolyRaw (fun x : State × Bool => !x.1.2.2.2.1 && !x.2) :=
    PolyRaw.boolOp (fun u v => !u && !v) hb₀ hb
  have hc₃ : PolyRaw (fun x : State × Bool => x.1.2.1 + 3) :=
    (PolyRaw.comp (PolyRaw.comp (PolyRaw.comp hc PolyRaw.succ) PolyRaw.succ) PolyRaw.succ).congr
      fun _ => rfl
  have hthen : PolyRaw (fun x : State × Bool =>
      ((if !x.1.2.2.2.1 && !x.2 then 0 else x.1.1 + 1, x.1.2.1 + 3, false, false,
        x.1.2.2.2.2 ++ [(x.1.2.2.2.1, x.2, x.1.1, x.1.2.1)]) : State)) :=
    PolyRaw.pair (PolyRaw.ite hend (PolyRaw.const 0) (PolyRaw.comp hj PolyRaw.succ))
      (PolyRaw.pair hc₃ (PolyRaw.pair (PolyRaw.const false) (PolyRaw.pair (PolyRaw.const false)
        (PolyRaw.append hacc (PolyRaw.singleton
          (PolyRaw.pair hb₀ (PolyRaw.pair hb (PolyRaw.pair hj hc))))))))
  have helse : PolyRaw (fun x : State × Bool =>
      ((x.1.1, x.1.2.1, true, x.2, x.1.2.2.2.2) : State)) :=
    PolyRaw.pair hj (PolyRaw.pair hc (PolyRaw.pair (PolyRaw.const true) (PolyRaw.pair hb hacc)))
  exact PolyRaw.ite hp hthen helse

private theorem polyRecords : PolyRaw (fun w : List Bool => records w 0 w.length) := by
  have hfold := PolyRaw.foldl polyStep _ fold_poly
  have hinit : PolyRaw (fun w : List Bool => ((0, w.length, false, false, []) : State)) :=
    PolyRaw.pair (PolyRaw.const 0) (PolyRaw.pair PolyRaw.length (PolyRaw.pair
      (PolyRaw.const false) (PolyRaw.pair (PolyRaw.const false) PolyRaw.nil)))
  have hacc : PolyRaw (fun s : State => s.2.2.2.2) :=
    PolyRaw.comp (PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.snd) PolyRaw.snd
  refine (PolyRaw.comp (PolyRaw.comp (PolyRaw.pair hinit PolyRaw.id) hfold) hacc).congr
    fun w => ?_
  simp only
  rw [foldl_step, List.nil_append]

private theorem polyBlock : PolyRaw block := by
  have hb₀ : PolyRaw (fun r : Bool × Bool × ℕ × ℕ => r.1) := PolyRaw.fst
  have hb₁ : PolyRaw (fun r : Bool × Bool × ℕ × ℕ => r.2.1) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hj : PolyRaw (fun r : Bool × Bool × ℕ × ℕ => r.2.2.1) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.fst
  have hc : PolyRaw (fun r : Bool × Bool × ℕ × ℕ => r.2.2.2) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.snd
  have hend : PolyRaw (fun r : Bool × Bool × ℕ × ℕ => !r.1 && !r.2.1) :=
    PolyRaw.boolOp (fun u v => !u && !v) hb₀ hb₁
  have hc₁ : PolyRaw (fun r : Bool × Bool × ℕ × ℕ => r.2.2.2 + 1) := PolyRaw.comp hc PolyRaw.succ
  have hc₂ : PolyRaw (fun r : Bool × Bool × ℕ × ℕ => r.2.2.2 + 2) :=
    (PolyRaw.comp hc₁ PolyRaw.succ).congr fun _ => rfl
  have hL : PolyRaw (fun r : Bool × Bool × ℕ × ℕ =>
      if r.1 then (if r.2.1 then (2, r.2.2.1, 0) else (3, r.2.2.1, 0))
        else ((5, 0, 0) : ℕ × ℕ × ℕ)) :=
    PolyRaw.ite hb₀ (PolyRaw.ite hb₁ (PolyRaw.pair (PolyRaw.const 2)
      (PolyRaw.pair hj (PolyRaw.const 0))) (PolyRaw.pair (PolyRaw.const 3)
        (PolyRaw.pair hj (PolyRaw.const 0)))) (PolyRaw.const _)
  have hR : PolyRaw (fun r : Bool × Bool × ℕ × ℕ =>
      if !r.1 && !r.2.1 then ((5, 0, 0) : ℕ × ℕ × ℕ) else (1, r.2.2.2, r.2.2.2 + 2)) :=
    PolyRaw.ite hend (PolyRaw.const _) (PolyRaw.pair (PolyRaw.const 1) (PolyRaw.pair hc hc₂))
  have hA : PolyRaw (fun r : Bool × Bool × ℕ × ℕ =>
      if !r.1 && !r.2.1 then ((0, r.2.2.2 + 1, r.2.2.2) : ℕ × ℕ × ℕ)
        else (0, r.2.2.2 + 1, r.2.2.2 + 1)) :=
    PolyRaw.ite hend (PolyRaw.pair (PolyRaw.const 0) (PolyRaw.pair hc₁ hc))
      (PolyRaw.pair (PolyRaw.const 0) (PolyRaw.pair hc₁ hc₁))
  exact PolyRaw.cons hL (PolyRaw.cons hR (PolyRaw.singleton hA))

private theorem polyCircuitOf : PolyRaw circuitOf := by
  have hg : PolyRaw (fun w : List Bool => (records w 0 w.length).flatMap block) :=
    PolyRaw.listFlatMap (h := fun w : List Bool => records w 0 w.length) (f := fun _ r => block r)
      polyRecords (PolyRaw.comp PolyRaw.snd polyBlock)
  exact PolyRaw.pair PolyRaw.length
    (PolyRaw.cons (PolyRaw.const _) (PolyRaw.cons (PolyRaw.const _) hg))

/-! ### The reduction -/

-- The map on bit strings: the encoded circuit of the formula bits.
private def reduce (w : List Bool) : List Bool := bitEncode (circuitOf w)

private theorem polyReduce : IsPolyTime reduce :=
  (PolyRaw.isPolyTime polyCircuitOf).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem reduce_correct (w : List Bool) : denseSatDec w = circuitSatDec (reduce w) := by
  simp only [reduce, circuitSatDec, bitDecode_bitEncode, denseSatDec]
  exact decide_eq_decide.mpr ⟨fun h => ⟨wellFormed_circuitOf w, (feasible_iff w).mpr h⟩,
    fun h => (feasible_iff w).mp h.2⟩

/-- **3SAT reduces to CIRCUIT SAT.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness* (1979), CIRCUIT SATISFIABILITY; S. A.
Cook, "The complexity of theorem-proving procedures" (1971). -/
public theorem sat3Dec_polyManyOneRed_circuitSat :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec circuitSatDec :=
  (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    Cslib.Complexity.Karp.sat3Dec_npComplete.1).trans ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.CircuitSat
