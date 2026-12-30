/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense

/-!
# Signed triples for the planar cubic matching reduction

Use one triple per entry of the padded dense mask. The two boundary values and disabled
literals use one reference variable. In the orientation where the reference is false, the
tests allow the running disjunction as a witness and prevent it from becoming true before
any literal is true. A final tautology keeps the table nonempty even for the empty formula.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic

open Cslib.Complexity.DenseSAT DominatingSetPartialGrid.Construction

/-- A table of ternary tests, with the three signed keys of row `s` at indices
`3 * s`, `3 * s + 1`, and `3 * s + 2`. A true sign complements its key's value. -/
structure Triples where
  count : ℕ
  entry : ℕ → ℕ × Bool

/-- The three bits are not all equal. -/
def mixed (x y z : Bool) : Prop := ¬(x = y ∧ y = z)

/-- The value read at occurrence `r`, with its sign applied to the key assignment `a`. -/
def Triples.read (t : Triples) (a : ℕ → Bool) (r : ℕ) : Bool :=
  if (t.entry r).2 then !(a (t.entry r).1) else a (t.entry r).1

/-- The assignment gives both truth values in every test of the table. -/
def Triples.accepts (t : Triples) (a : ℕ → Bool) : Prop :=
  ∀ s < t.count, mixed (t.read a (3 * s)) (t.read a (3 * s + 1)) (t.read a (3 * s + 2))

private theorem normalized (t : Triples) :
    (∃ a, t.accepts a) ↔ ∃ a, a 0 = false ∧ t.accepts a := by
  refine ⟨?_, fun ⟨a, _, h⟩ => ⟨a, h⟩⟩
  rintro ⟨a, h⟩
  cases ha : a 0 with
  | false => exact ⟨a, ha, h⟩
  | true =>
    refine ⟨fun j => !(a j), by simp [ha], fun i hi => ?_⟩
    have e (r) : t.read (fun j => !(a j)) r = !(t.read a r) := by
      unfold Triples.read
      split <;> rfl
    simpa only [e, mixed, Bool.not_inj_iff] using h i hi

namespace Chain

/-- The cut entering a mask entry at width `2 * n`. Every row starts at key zero. -/
def cut (n s : ℕ) : ℕ := if s % (2 * n) = 0 then 0 else 1 + n + s

/-- At mask entry `s`, position zero reads the left cut, one reads the flagged literal
or the reference, and later positions read the complemented next cut except at a row
end, where they read the uncomplemented reference. -/
def clauseEntry (n : ℕ) (b : List Bool) (s k : ℕ) : ℕ × Bool :=
  let j := s % (2 * n)
  if k = 0 then (cut n s, false)
  else if k = 1 then
    if b.getD s false then (1 + j / 2, decide (j % 2 ≠ 0)) else (0, false)
  else (cut n (s + 1), decide ((s + 1) % (2 * n) ≠ 0))

/-- For `m` rows of width `2 * n`, use the indicated mask in row-major order with
missing bits false. Key zero is the reference, keys `1` through `n` represent variables,
and later keys represent interior cuts. The extra test is always mixed. -/
def table (m n : ℕ) (b : List Bool) : Triples where
  count := m * (2 * n) + 1
  entry r := if r / 3 < m * (2 * n) then clauseEntry n b (r / 3) (r % 3)
    else (0, decide (r % 3 = 2))

private def lit (n : ℕ) (b : List Bool) (v : ℕ → Bool) (i j : ℕ) : Bool :=
  b.getD (i * (2 * n) + j) false && (v (j / 2) == decide (j % 2 = 0))

private def state (n : ℕ) (a : ℕ → Bool) (i j : ℕ) : Bool :=
  if j = 2 * n then true else if j = 0 then false else a (1 + n + (i * (2 * n) + j))

private theorem table_iff {m n : ℕ} {b : List Bool} {a : ℕ → Bool} (ha : a 0 = false) :
    (table m n b).accepts a ↔ ∀ i < m, ∀ j < 2 * n,
      mixed (state n a i j) (lit n b (fun k => a (1 + k)) i j) (!(state n a i (j + 1))) := by
  let t := table m n b
  have aux (i j : ℕ) (hi : i < m) (hj : j < 2 * n) :
      let s := i * (2 * n) + j
      mixed (t.read a (3 * s)) (t.read a (3 * s + 1)) (t.read a (3 * s + 2)) ↔
        mixed (state n a i j) (lit n b (fun k => a (1 + k)) i j) (!(state n a i (j + 1))) := by
    let s := i * (2 * n) + j
    have hb := Nat.mul_le_mul_right (2 * n) hi
    rw [Nat.succ_mul] at hb
    have hs : s < m * (2 * n) := by unfold s; omega
    have hm : s % (2 * n) = j := Nat.mul_add_mod_of_lt hj
    have hn : (s + 1) % (2 * n) = 0 ↔ j + 1 = 2 * n := by
      dsimp [s]
      rw [Nat.add_assoc]
      by_cases e : j + 1 = 2 * n
      · rw [e, ← Nat.succ_mul, Nat.mul_mod_left]
        simp
      rw [Nat.mul_add_mod_of_lt (show j + 1 < 2 * n by omega)]
      omega
    have data (k : ℕ) (hk : k < 3) : t.entry (3 * s + k) = clauseEntry n b s k := by
      simp only [t, table, show (3 * s + k) / 3 = s by omega,
        show (3 * s + k) % 3 = k by omega, hs, ↓reduceIte]
    have e0 := data 0 (by decide)
    rw [Nat.add_zero] at e0
    change mixed (t.read a (3 * s)) (t.read a (3 * s + 1)) (t.read a (3 * s + 2)) ↔ _
    apply iff_of_eq
    congr 1
    · simp only [Triples.read, e0, clauseEntry, cut, hm, state, hj.ne, ↓reduceIte]
      by_cases hz : j = 0 <;> simp [hz, ha, s]
    · simp only [Triples.read, data 1 (by decide), clauseEntry, hm, lit]
      change _ = (b.getD s false && (a (1 + j / 2) == decide (j % 2 = 0)))
      cases e : b.getD s false <;> by_cases he : j % 2 = 0 <;> simp [he, ha]
    · simp only [Triples.read, data 2 (by decide), clauseEntry, cut, hn, ne_eq, state]
      by_cases he : j + 1 = 2 * n <;> simp [he, ha, s, Nat.add_assoc]
  constructor
  · intro h i hi j hj
    refine (aux i j hi hj).mp (h _ ?_)
    have := Nat.mul_le_mul_right (2 * n) hi
    rw [Nat.succ_mul] at this
    change _ < m * (2 * n) + 1
    omega
  · intro h s hs
    change s < m * (2 * n) + 1 at hs
    by_cases he : s = m * (2 * n)
    · simp only [Triples.read, table, show (3 * s) / 3 = s by omega,
        show (3 * s + 1) / 3 = s by omega, show (3 * s + 2) / 3 = s by omega,
        show (3 * s) % 3 = 0 by omega, show (3 * s + 1) % 3 = 1 by omega,
        show (3 * s + 2) % 3 = 2 by omega, show ¬s < m * (2 * n) by omega, ↓reduceIte]
      simp [ha, mixed]
    have hn : 0 < 2 * n := by by_contra! h; simp [show 2 * n = 0 by omega] at hs he; omega
    have hi := (Nat.div_lt_iff_lt_mul hn).mpr (show s < m * (2 * n) by omega)
    have hj := Nat.mod_lt s hn
    have e := (aux _ _ hi hj).mpr (h _ hi _ hj)
    rwa [Nat.mul_comm (s / (2 * n)), Nat.div_add_mod] at e

private theorem rows {m n : ℕ} {b : List Bool} (hn : 0 < n) :
    (∃ a, (table m n b).accepts a) ↔
      ∃ v, ∀ i < m, ∃ j < 2 * n, lit n b v i j = true := by
  rw [normalized]
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨fun k => a (1 + k), fun i hi => ?_⟩
    have step := (table_iff ha).mp h i hi
    by_contra! hnone
    have zero (j : ℕ) (hj : j ≤ 2 * n) : state n a i j = false := by
      induction j with
      | zero => simp [state, hn.ne']
      | succ j ih =>
        have hmix := step j hj
        have hfalse := hnone j hj
        simpa [mixed, ih (by omega), hfalse] using hmix
    simpa [state] using zero (2 * n) le_rfl
  · rintro ⟨v, h⟩
    classical
    let seen (i j : ℕ) := decide (∃ k < j, lit n b v i k = true)
    let a (k : ℕ) : Bool :=
      if k = 0 then false else if k ≤ n then v (k - 1) else
        let s := k - (1 + n)
        seen (s / (2 * n)) (s % (2 * n))
    have ha : a 0 = false := by simp [a]
    refine ⟨a, ha, (table_iff ha).mpr ?_⟩
    intro i hi j hj
    have e (k : ℕ) (hk : k ≤ 2 * n) : state n a i k = seen i k := by
      by_cases he : k = 2 * n
      · subst k
        simp [state, seen, h i hi]
      by_cases hz : k = 0
      · subst k
        simp [state, seen, hn.ne']
      have hlt : k < 2 * n := by omega
      have hd : (i * (2 * n) + k) / (2 * n) = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt,
          Nat.zero_add]
      simp only [state, he, hz, ↓reduceIte]
      simp only [a, show 1 + n + (i * (2 * n) + k) ≠ 0 by omega,
        show ¬1 + n + (i * (2 * n) + k) ≤ n by omega, ↓reduceIte, Nat.add_sub_cancel_left,
        hd, Nat.mul_add_mod_of_lt hlt]
    have hl : lit n b (fun k => a (1 + k)) i j = lit n b v i j := by
      simp only [lit, a, show 1 + j / 2 ≠ 0 by omega, show 1 + j / 2 ≤ n by omega,
        ↓reduceIte, Nat.add_sub_cancel_left]
    have hs : seen i (j + 1) = (seen i j || lit n b v i j) := by
      apply Bool.eq_iff_iff.mpr
      simp only [seen, decide_eq_true_eq, Bool.or_eq_true]
      constructor
      · rintro ⟨k, hk, ht⟩
        by_cases hkj : k = j
        · exact Or.inr (hkj ▸ ht)
        exact Or.inl ⟨k, by omega, ht⟩
      · rintro (⟨k, hk, ht⟩ | ht)
        · exact ⟨k, by omega, ht⟩
        exact ⟨j, by omega, ht⟩
    rw [e j hj.le, e (j + 1) hj, hl, hs]
    cases seen i j <;> cases lit n b v i j <;> simp [mixed]

/-- For positive width parameter `n` bounding the lengths of all dense clauses,
the padded signed triples have a satisfying assignment exactly when the dense
formula does. The mask test uses `getD_paddedBits`. -/
theorem padded_iff {φ : CNF} {n : ℕ} (hn : 0 < n) (hφ : ∀ c ∈ φ, c.length ≤ n) :
    (∃ a, (table φ.length n (paddedBits n φ)).accepts a) ↔ ∃ v, cnfSat φ v := by
  rw [rows hn]
  constructor
  · rintro ⟨v, h⟩
    refine ⟨(List.range n).map v, fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨j, hj, hl⟩ := h i hi
    rw [lit, Bool.and_eq_true, getD_paddedBits hφ hi hj, beq_iff_eq] at hl
    refine ⟨j / 2, _, hl.1, ?_⟩
    rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, hl.2]
  · rintro ⟨v, h⟩
    refine ⟨fun k => v.getD k false, fun i hi => ?_⟩
    have hm := List.getElem_mem hi
    obtain ⟨k, x, hk, hx⟩ := h _ hm
    have hkn := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hk).choose (hφ _ hm)
    have hv : v.getD k false = x := by rw [List.getD_eq_getElem?_getD, hx]; rfl
    let j := 2 * k + (!x).toNat
    have hj : j < 2 * n ∧ j / 2 = k ∧ decide (j % 2 = 0) = x := by
      cases x <;> simp [j] <;> omega
    refine ⟨j, hj.1, ?_⟩
    rw [lit, Bool.and_eq_true, getD_paddedBits hφ hi hj.1, beq_iff_eq, hj.2.1, hj.2.2]
    exact ⟨hk, hv⟩

/-- With zero rows the tautological test admits an assignment at width zero. -/
theorem empty : ∃ a, (table 0 0 []).accepts a := by
  refine ⟨fun _ => false, fun s hs => ?_⟩
  have : s = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hs)
  subst s
  simp [mixed, Triples.read, table]

end Chain
end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic
