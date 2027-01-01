/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.SuccinctThreeSAT.Internal.Gates

/-!
# Descriptors of local clause systems

An index of `c + m + M` bits is read as a triple `(κ, t, u)` of a kind `κ < 2 ^ c`, a row
`t < 2 ^ m` and a column `u < 2 ^ M`. In a local clause system literal `j` of clause `(κ, t, u)`
is a variable in row `t` or `t + 1` and in column `u` or `u + 1`, taken cyclically; its kind, the
two offsets and its polarity depend only on `κ`, on `j` and on seven tests of `t` and `u` (`flag`),
one of which reads bit `u` of a word `x`. `LocalSat` says that such a system is satisfiable.

`Dims.circ` is a succinct 3SAT descriptor of a local clause system: it is well-formed
(`Dims.s3WellFormed_circ`), and the formula that it describes is satisfiable exactly when the local
clause system is (`Dims.satisfiable_circ_iff`).
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete.Internal

/-! ### Local clause systems -/

-- The tests of row `t` and column `u`: whether `t` is the first or the last row, whether `u` is the
-- first or the last column, whether `u` equals or is below the length of the word, and bit `u` of
-- the word.
@[expose] def flag (x : List Bool) (m M t u : ℕ) : ℕ → Bool
  | 0 => decide (t = 0)
  | 1 => decide (t + 1 = 2 ^ m)
  | 2 => decide (u = 0)
  | 3 => decide (u + 1 = 2 ^ M)
  | 4 => decide (u = x.length)
  | 5 => decide (u < x.length)
  | _ => x.getD u false

-- A literal of a local clause system: its kind, whether it lies in the next row, whether it lies
-- in the next column, and its polarity.
abbrev Lit := ℕ × Bool × Bool × Bool

-- The local clause system is satisfiable. Literal `j` of clause `(κ, t, u)` is given by `cl`
-- from `κ`, `j` and the seven tests of `t` and `u`; rows and columns are cyclic.
@[expose] def LocalSat (cl : ℕ → ℕ → (Fin 7 → Bool) → Lit) (x : List Bool) (c m M : ℕ) : Prop :=
  ∃ σ : ℕ → ℕ → ℕ → Bool, ∀ κ < 2 ^ c, ∀ t < 2 ^ m, ∀ u < 2 ^ M, ∃ j < 3,
    σ (cl κ j fun i => flag x m M t u i).1
      ((t + (cl κ j fun i => flag x m M t u i).2.1.toNat) % 2 ^ m)
      ((u + (cl κ j fun i => flag x m M t u i).2.2.1.toNat) % 2 ^ M) =
        (cl κ j fun i => flag x m M t u i).2.2.2

/-! ### The descriptor -/

-- The sizes of a local clause system: the widths of the three fields of an index and the length
-- of the word that the tests read.
structure Dims where
  -- Width of the kind.
  c : ℕ
  -- Width of the row.
  m : ℕ
  -- Width of the column.
  M : ℕ
  -- Length of the word.
  len : ℕ

namespace Dims

variable (d : Dims)

-- The width of an index.
@[expose] def n : ℕ := d.c + d.m + d.M

-- The index of the first gate of layer `i` of `circ` is `bi`, for `2 ≤ i ≤ 12`.
@[expose] def b2 : ℕ := 2 * (d.n + 2)
@[expose] def b3 : ℕ := d.b2 + (d.len + 1)
@[expose] def b4 : ℕ := d.b3 + d.len
@[expose] def b5 : ℕ := d.b4 + 7
@[expose] def b6 : ℕ := d.b5 + 7
@[expose] def b7 : ℕ := d.b6 + 2 ^ (d.c + 9)
@[expose] def b8 : ℕ := d.b7 + 2
@[expose] def b9 : ℕ := d.b8 + (d.m + d.M)
@[expose] def b10 : ℕ := d.b9 + (d.m + d.M)
@[expose] def b11 : ℕ := d.b10 + (d.m + d.M)
@[expose] def b12 : ℕ := d.b11 + (d.m + d.M)

-- The gate that tests whether input `i` is `b`.
@[expose] def lit (b : Bool) (i : ℕ) : ℕ := if b then i else d.n + 2 + i

-- The gate that tests whether bit `i` of the `c + 9` bits `κ`, `j` and tests is `b`.
@[expose] def wire (b : Bool) (i : ℕ) : ℕ :=
  if i < d.c then d.lit b i else if i < d.c + 2 then d.lit b (d.m + d.M + i)
    else (if b then d.b4 else d.b5) + (i - (d.c + 2))

-- Whether the column is `j`.
@[expose] def isCol (j : ℕ) : S3Gate :=
  (3, (List.range d.M).map fun i => d.lit (j.testBit i) (d.c + d.m + i))

-- Whether the column is `j` and bit `j` of the word is true.
@[expose] def isColBit (x : List Bool) (j : ℕ) : S3Gate :=
  if x.getD j false then (4, [d.b2 + j]) else (1, [0])

-- The seven tests of row and column, in the order of `flag`.
@[expose] def flagGate : ℕ → S3Gate
  | 0 => (3, (List.range d.m).map fun i => d.n + 2 + (d.c + i))
  | 1 => (3, (List.range d.m).map fun i => d.c + i)
  | 2 => (4, [d.b2])
  | 3 => (3, (List.range d.M).map fun i => d.c + d.m + i)
  | 4 => (4, [d.b2 + d.len])
  | 5 => (4, (List.range d.len).map fun i => d.b2 + i)
  | _ => (4, (List.range d.len).map fun i => d.b3 + i)

-- Whether the `c + 9` bits form the number `z`.
@[expose] def minterm (z : ℕ) : S3Gate :=
  (3, (List.range (d.c + 9)).map fun i => d.wire (z.testBit i) i)

-- The Boolean function `f` of the `c + 9` bits.
@[expose] def func (f : ℕ → Bool) : S3Gate :=
  (4, ((List.range (2 ^ (d.c + 9))).filter f).map fun z => d.b6 + z)

-- The carry into bit `b` of the row, or into bit `b - m` of the column.
@[expose] def carry (b : ℕ) : S3Gate :=
  if b < d.m then (3, d.b7 :: (List.range b).map fun i => d.c + i)
    else (3, (d.b7 + 1) :: (List.range (b - d.m)).map fun i => d.c + d.m + i)

-- The lengths and gates of the layers of `circ`.
@[expose] def layers (x : List Bool) (F : ℕ → ℕ → Bool) : List (ℕ × (ℕ → S3Gate)) :=
  [(d.n + 2, fun i => (0, [i])),
   (d.n + 2, fun i => (2, [i])),
   (d.len + 1, d.isCol),
   (d.len, d.isColBit x),
   (7, d.flagGate),
   (7, fun i => (2, [d.b4 + i])),
   (2 ^ (d.c + 9), d.minterm),
   (2, fun k => d.func (F (d.c + k))),
   (d.m + d.M, d.carry),
   (d.m + d.M, fun b => (2, [d.b8 + b])),
   (d.m + d.M, fun b => (3, [d.c + b, d.b9 + b])),
   (d.m + d.M, fun b => (3, [d.n + 2 + (d.c + b), d.b8 + b])),
   (d.c, fun b => d.func (F b)),
   (d.m + d.M, fun b => (4, [d.b10 + b, d.b11 + b])),
   (1, fun _ => d.func (F (d.c + 2)))]

-- The descriptor of the local clause system whose literals are given by the functions `F`: bit
-- `b < c` of the kind by `F b`, the two offsets by `F c` and `F (c + 1)`, the polarity by
-- `F (c + 2)`.
@[expose] def circ (x : List Bool) (F : ℕ → ℕ → Bool) : List S3Gate := ofLayers (d.layers x F)

variable {d} {x : List Bool} {F : ℕ → ℕ → Bool}

private theorem length_circ : (d.circ x F).length = d.b12 + (d.n + 1) := by
  rw [circ, length_ofLayers]
  simp [offset, layers, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, n]
  omega

/-! ### The descriptor is well-formed -/

private theorem lit_lt {b : Bool} {i : ℕ} (hi : i < d.n + 2) : d.lit b i < d.b2 := by
  unfold lit b2
  split <;> omega

private theorem wire_lt {b : Bool} {i : ℕ} (hi : i < d.c + 9) : d.wire b i < d.b6 := by
  have h₁ : d.b2 ≤ d.b6 := by simp only [b6, b5, b4, b3]; omega
  have hn : d.n = d.c + d.m + d.M := rfl
  unfold wire
  split
  · exact (lit_lt (by omega)).trans_le h₁
  · split
    · exact (lit_lt (by omega)).trans_le h₁
    · simp only [b6, b5]
      split <;> omega

private theorem func_ok {f : ℕ → Bool} {b : ℕ} (hb : d.b7 ≤ b) : GateOk d.n b (d.func f) := by
  intro a ha
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
  have := List.mem_range.mp (List.mem_filter.mp hz).1
  simp only [b7] at hb
  omega

private theorem okFrom_circ : OkFrom d.n 0 (d.circ x F) := by
  have hn : d.n = d.c + d.m + d.M := rfl
  have hp := Nat.two_pow_pos (d.c + 9)
  unfold circ
  refine .layer (fun i hi => hi) <| .layer (fun i hi => ?_) <| .layer (fun j _ a ha => ?_) <|
    .layer (fun j hj => ?_) <| .layer (fun i hi => ?_) <| .layer (fun i hi => ?_) <|
    .layer (fun z _ a ha => ?_) <| .layer (fun k _ => func_ok ?_) <| .layer (fun b hb => ?_) <|
    .layer (fun b hb => ?_) <| .layer (fun b hb a ha => ?_) <| .layer (fun b hb a ha => ?_) <|
    .layer (fun b _ => func_ok ?_) <| .layer (fun b hb a ha => ?_) <|
    .layer (fun _ _ => func_ok ?_) (okFrom_nil _ _)
  · change i < _
    omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have := lit_lt (d := d) (b := j.testBit i) (i := d.c + d.m + i)
      (by have := List.mem_range.mp hi; omega)
    simp only [b2] at this
    omega
  · change GateOk d.n _ (d.isColBit x j)
    unfold isColBit
    split
    · intro a ha
      rw [List.mem_singleton.mp ha]
      simp only [b2]
      omega
    · exact Nat.zero_le 1
  · change GateOk d.n _ (d.flagGate i)
    unfold flagGate
    split <;> intro a ha
    all_goals
      first
        | (obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
           have := List.mem_range.mp hk
           simp only [b3, b2]
           omega)
        | (obtain rfl := List.mem_singleton.mp ha
           simp only [b2]
           omega)
  · change d.b4 + i < _
    simp only [b4, b3, b2]
    omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have := wire_lt (d := d) (b := z.testBit i) (List.mem_range.mp hi)
    simp only [b6, b5, b4, b3, b2] at this
    omega
  · simp only [b7, b6, b5, b4, b3, b2]
    omega
  · change GateOk d.n _ (d.carry b)
    unfold carry
    split <;> intro a ha <;> rcases List.mem_cons.mp ha with rfl | ha
    · simp only [b7, b6, b5, b4, b3, b2]
      omega
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
      have := List.mem_range.mp hk
      omega
    · simp only [b7, b6, b5, b4, b3, b2]
      omega
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
      have := List.mem_range.mp hk
      omega
  · change d.b8 + b < _
    simp only [b8, b7, b6, b5, b4, b3, b2]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp only [b9, b8, b7, b6, b5, b4, b3, b2] <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp only [b8, b7, b6, b5, b4, b3, b2] <;> omega
  · simp only [b7, b6, b5, b4, b3, b2]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp only [b11, b10, b9, b8, b7, b6, b5, b4, b3, b2] <;> omega
  · simp only [b7, b6, b5, b4, b3, b2]
    omega

theorem s3WellFormed_circ : s3WellFormed (d.circ x F) d.n :=
  s3WellFormed_iff.mpr ⟨by rw [length_circ]; omega, okFrom_circ⟩

/-! ### Positions of the layers -/

private theorem at_layers (i : ℕ) {b ℓ : ℕ} {g : ℕ → S3Gate}
    (h : (d.layers x F)[i]? = some (ℓ, g)) (hb : offset (d.layers x F) i = b) :
    At (d.circ x F) b ℓ g :=
  hb ▸ at_ofLayers h

private theorem at_input : At (d.circ x F) 0 (d.n + 2) fun i => (0, [i]) :=
  at_layers 0 rfl (by simp [offset, layers])

private theorem at_neg : At (d.circ x F) (d.n + 2) (d.n + 2) fun i => (2, [i]) :=
  at_layers 1 rfl (by simp [offset, layers])

private theorem at_isCol : At (d.circ x F) d.b2 (d.len + 1) d.isCol :=
  at_layers 2 rfl (by simp [offset, layers, b2]; omega)

private theorem at_isColBit : At (d.circ x F) d.b3 d.len (d.isColBit x) :=
  at_layers 3 rfl (by simp [offset, layers, b3, b2]; omega)

private theorem at_flagGate : At (d.circ x F) d.b4 7 d.flagGate :=
  at_layers 4 rfl (by simp [offset, layers, b4, b3, b2]; omega)

private theorem at_negFlag : At (d.circ x F) d.b5 7 fun i => (2, [d.b4 + i]) :=
  at_layers 5 rfl (by simp [offset, layers, b5, b4, b3, b2]; omega)

private theorem at_minterm : At (d.circ x F) d.b6 (2 ^ (d.c + 9)) d.minterm :=
  at_layers 6 rfl (by simp [offset, layers, b6, b5, b4, b3, b2]; omega)

private theorem at_offsets : At (d.circ x F) d.b7 2 fun k => d.func (F (d.c + k)) :=
  at_layers 7 rfl (by simp [offset, layers, b7, b6, b5, b4, b3, b2]; omega)

private theorem at_carry : At (d.circ x F) d.b8 (d.m + d.M) d.carry :=
  at_layers 8 rfl (by simp [offset, layers, b8, b7, b6, b5, b4, b3, b2]; omega)

private theorem at_negCarry : At (d.circ x F) d.b9 (d.m + d.M) fun b => (2, [d.b8 + b]) :=
  at_layers 9 rfl (by simp [offset, layers, b9, b8, b7, b6, b5, b4, b3, b2]; omega)

private theorem at_noCarry : At (d.circ x F) d.b10 (d.m + d.M) fun b => (3, [d.c + b, d.b9 + b]) :=
  at_layers 10 rfl (by simp [offset, layers, b10, b9, b8, b7, b6, b5, b4, b3, b2]; omega)

private theorem at_flip : At (d.circ x F) d.b11 (d.m + d.M) fun b =>
    (3, [d.n + 2 + (d.c + b), d.b8 + b]) :=
  at_layers 11 rfl (by simp [offset, layers, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2]; omega)

private theorem at_kind : At (d.circ x F) d.b12 d.c fun b => d.func (F b) :=
  at_layers 12 rfl (by simp [offset, layers, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2]; omega)

private theorem at_sum : At (d.circ x F) (d.b12 + d.c) (d.m + d.M) fun b =>
    (4, [d.b10 + b, d.b11 + b]) :=
  at_layers 13 rfl (by simp [offset, layers, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2]; omega)

private theorem at_polarity : At (d.circ x F) (d.b12 + d.n) 1 fun _ => d.func (F (d.c + 2)) :=
  at_layers 14 rfl (by
    simp [offset, layers, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, n]
    omega)

/-! ### Bits of the fields of an index -/

private theorem testBit_field {a b w i : ℕ} (hb : b < 2 ^ w) :
    (b + 2 ^ w * a).testBit i = if i < w then b.testBit i else a.testBit (i - w) := by
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add a hb]

private theorem testBit_eq_false {b w i : ℕ} (hb : b < 2 ^ w) (hi : w ≤ i) :
    b.testBit i = false :=
  Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right two_pos hi))

private theorem eq_iff_testBit {a b w : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    a = b ↔ ∀ i < w, a.testBit i = b.testBit i := by
  refine ⟨fun h _ _ => h ▸ rfl, fun h => Nat.eq_of_testBit_eq fun i => ?_⟩
  by_cases hi : i < w
  · exact h i hi
  · rw [testBit_eq_false ha (by omega), testBit_eq_false hb (by omega)]

private theorem eq_zero_iff_testBit {a w : ℕ} (ha : a < 2 ^ w) :
    a = 0 ↔ ∀ i < w, a.testBit i = false := by
  simpa using eq_iff_testBit ha (Nat.two_pow_pos w)

private theorem succ_eq_iff_testBit {a w : ℕ} (ha : a < 2 ^ w) :
    a + 1 = 2 ^ w ↔ ∀ i < w, a.testBit i = true := by
  have hp := Nat.two_pow_pos w
  rw [show a + 1 = 2 ^ w ↔ a = 2 ^ w - 1 by omega,
    eq_iff_testBit ha (by omega : 2 ^ w - 1 < 2 ^ w)]
  refine forall₂_congr fun i hi => ?_
  simp [Nat.testBit_two_pow_sub_one, hi]

/-- Adding one flips a bit exactly when all the lower bits are true. -/
private theorem testBit_succ (a i : ℕ) :
    (a + 1).testBit i = (a.testBit i ^^ decide (∀ k < i, a.testBit k = true)) := by
  induction i generalizing a with
  | zero =>
    rw [Nat.testBit_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [Nat.add_mod, h]
  | succ i ih =>
    rw [Nat.testBit_succ, Nat.testBit_succ]
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · have h0 : a.testBit 0 = false := by simp [Nat.testBit_zero, h]
      have hf : ¬ ∀ k < i + 1, a.testBit k = true := fun hk => by
        have := hk 0 (Nat.succ_pos i)
        rw [h0] at this
        exact Bool.false_ne_true this
      rw [show (a + 1) / 2 = a / 2 by omega, decide_eq_false hf, Bool.xor_false]
    · have h0 : a.testBit 0 = true := by simp [Nat.testBit_zero, h]
      rw [show (a + 1) / 2 = a / 2 + 1 by omega, ih]
      congr 1
      refine decide_eq_decide.mpr ⟨fun hk k hki => ?_, fun hk k hki => ?_⟩
      · cases k with
        | zero => exact h0
        | succ k => rw [Nat.testBit_succ]; exact hk k (by omega)
      · rw [← Nat.testBit_succ]
        exact hk (k + 1) (by omega)

private theorem testBit_add_toNat_mod {a w i : ℕ} (b : Bool) (hi : i < w) :
    ((a + b.toNat) % 2 ^ w).testBit i =
      (a.testBit i ^^ (b && decide (∀ k < i, a.testBit k = true))) := by
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  cases b
  · simp
  · rw [Bool.true_and, Bool.toNat_true, testBit_succ]

private theorem s3BitsToNum_testBit (n V : ℕ) :
    s3BitsToNum ((List.range n).map V.testBit) = V % 2 ^ n := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_s3BitsToNum, Nat.testBit_mod_two_pow, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hi : i < n
  · simp [hi]
  · rw [List.getElem?_eq_none (by simpa using hi)]
    simp [hi]

/-! ### Values of the layers -/

section Values

variable (d) (x F)

/-- The index of clause `(κ, t, u)`. -/
private def index (κ t u : ℕ) : ℕ := κ + 2 ^ d.c * (t + 2 ^ d.m * u)

/-- The inputs on which the descriptor computes literal `j` of clause `(κ, t, u)`. -/
private def inputs (κ t u j : ℕ) : List Bool := s3BitsOf (d.index κ t u) d.n ++ s3BitsOf j 2

private abbrev val (κ t u j : ℕ) : ℕ → Bool := gateVal (d.circ x F) (d.inputs κ t u j) d.n

variable {d x F} {κ t u j : ℕ}

private theorem getD_inputs {i : ℕ} (hi : i < d.n + 2) : (d.inputs κ t u j).getD i false =
    if i < d.n then (d.index κ t u).testBit i else j.testBit (i - d.n) := by
  have hl : (s3BitsOf (d.index κ t u) d.n).length = d.n := by simp [s3BitsOf]
  unfold inputs
  split
  · rw [List.getD_append _ _ _ _ (by omega), getD_s3BitsOf, decide_eq_true ‹_›, Bool.true_and]
  · rw [List.getD_append_right _ _ _ _ (by omega), getD_s3BitsOf, hl,
      decide_eq_true (by omega), Bool.true_and]

private theorem val_at {b ℓ i : ℕ} {g : ℕ → S3Gate} (h : At (d.circ x F) b ℓ g) (hi : i < ℓ) :
    val d x F κ t u j (b + i) =
      gateSem (fun i => (d.inputs κ t u j).getD i false) (val d x F κ t u j) (g i) :=
  h.val okFrom_circ (d.inputs κ t u j) hi

private theorem val_input {i : ℕ} (hi : i < d.n + 2) :
    val d x F κ t u j i = (d.inputs κ t u j).getD i false := by
  simpa [gateSem] using val_at (κ := κ) (t := t) (u := u) (j := j) at_input hi

private theorem val_lit {i : ℕ} (b : Bool) (hi : i < d.n + 2) :
    val d x F κ t u j (d.lit b i) = ((d.inputs κ t u j).getD i false == b) := by
  unfold lit
  cases b
  · rw [ite_eq_right Bool.false_ne_true, val_at at_neg hi]
    simp only [gateSem]
    rw [val_input hi]
    cases (d.inputs κ t u j).getD i false <;> rfl
  · rw [ite_eq_left rfl, val_input hi]
    cases (d.inputs κ t u j).getD i false <;> rfl

private theorem getD_kind {i : ℕ} (hκ : κ < 2 ^ d.c) (hi : i < d.c) :
    (d.inputs κ t u j).getD i false = κ.testBit i := by
  have hn : d.n = d.c + d.m + d.M := rfl
  rw [getD_inputs (by omega), ite_eq_left (by omega), index, testBit_field hκ, ite_eq_left hi]

private theorem getD_row {i : ℕ} (hκ : κ < 2 ^ d.c) (ht : t < 2 ^ d.m) (hi : i < d.m) :
    (d.inputs κ t u j).getD (d.c + i) false = t.testBit i := by
  have hn : d.n = d.c + d.m + d.M := rfl
  rw [getD_inputs (by omega), ite_eq_left (by omega), index, testBit_field hκ,
    ite_eq_right (by omega), Nat.add_sub_cancel_left, testBit_field ht, ite_eq_left hi]

private theorem getD_col {i : ℕ} (hκ : κ < 2 ^ d.c) (ht : t < 2 ^ d.m) (hi : i < d.M) :
    (d.inputs κ t u j).getD (d.c + d.m + i) false = u.testBit i := by
  have hn : d.n = d.c + d.m + d.M := rfl
  rw [getD_inputs (by omega), ite_eq_left (by omega), index, testBit_field hκ,
    ite_eq_right (by omega), show d.c + d.m + i - d.c = d.m + i by omega, testBit_field ht,
    ite_eq_right (by omega), Nat.add_sub_cancel_left]

private theorem getD_pos {i : ℕ} (hi : i < 2) :
    (d.inputs κ t u j).getD (d.n + i) false = j.testBit i := by
  rw [getD_inputs (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

private theorem val_isCol {k : ℕ} (hκ : κ < 2 ^ d.c) (ht : t < 2 ^ d.m) (hu : u < 2 ^ d.M)
    (hM : d.len < 2 ^ d.M) (hk : k < d.len + 1) :
    val d x F κ t u j (d.b2 + k) = decide (u = k) := by
  have hn : d.n = d.c + d.m + d.M := rfl
  rw [val_at at_isCol hk]
  simp only [isCol, gateSem, List.all_map]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, eq_iff_testBit hu (by omega)]
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · have := h i (List.mem_range.mpr hi)
    rw [Function.comp_apply, val_lit _ (by omega), getD_col hκ ht hi] at this
    simpa using this
  · have hi := List.mem_range.mp hi
    rw [Function.comp_apply, val_lit _ (by omega), getD_col hκ ht hi]
    simpa using h i hi

private theorem val_isColBit {k : ℕ} (hκ : κ < 2 ^ d.c) (ht : t < 2 ^ d.m) (hu : u < 2 ^ d.M)
    (hM : d.len < 2 ^ d.M) (hk : k < d.len) :
    val d x F κ t u j (d.b3 + k) = (decide (u = k) && x.getD k false) := by
  rw [val_at at_isColBit hk, isColBit]
  cases x.getD k false
  · simp [gateSem]
  · simp only [ite_true, gateSem, List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
    exact val_isCol hκ ht hu hM (by omega)

private theorem val_flag {i : ℕ} (hκ : κ < 2 ^ d.c) (ht : t < 2 ^ d.m) (hu : u < 2 ^ d.M)
    (hM : d.len < 2 ^ d.M) (hx : x.length = d.len) (hi : i < 7) :
    val d x F κ t u j (d.b4 + i) = flag x d.m d.M t u i := by
  have hn : d.n = d.c + d.m + d.M := rfl
  rw [val_at at_flagGate hi]
  have hrow (i : ℕ) (hi : i < d.m) (b : Bool) :
      val d x F κ t u j (d.lit b (d.c + i)) = (t.testBit i == b) := by
    rw [val_lit _ (by omega), getD_row hκ ht hi]
  have hcol (i : ℕ) (hi : i < d.M) (b : Bool) :
      val d x F κ t u j (d.lit b (d.c + d.m + i)) = (u.testBit i == b) := by
    rw [val_lit _ (by omega), getD_col hκ ht hi]
  match i, hi with
  | 0, _ =>
    simp only [flagGate, gateSem, List.all_map, flag]
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, eq_zero_iff_testBit ht]
    refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
    · have := (hrow i hi false).symm.trans (h i (List.mem_range.mpr hi))
      simpa using this
    · refine (hrow i (List.mem_range.mp hi) false).trans ?_
      simp [h i (List.mem_range.mp hi)]
  | 1, _ =>
    simp only [flagGate, gateSem, List.all_map, flag]
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, succ_eq_iff_testBit ht]
    refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
    · have := (hrow i hi true).symm.trans (h i (List.mem_range.mpr hi))
      simpa using this
    · refine (hrow i (List.mem_range.mp hi) true).trans ?_
      simp [h i (List.mem_range.mp hi)]
  | 2, _ =>
    simp only [flagGate, gateSem, List.any_cons, List.any_nil, Bool.or_false, flag]
    exact val_isCol (k := 0) hκ ht hu hM (by omega)
  | 3, _ =>
    simp only [flagGate, gateSem, List.all_map, flag]
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, succ_eq_iff_testBit hu]
    refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
    · have := (hcol i hi true).symm.trans (h i (List.mem_range.mpr hi))
      simpa using this
    · refine (hcol i (List.mem_range.mp hi) true).trans ?_
      simp [h i (List.mem_range.mp hi)]
  | 4, _ =>
    simp only [flagGate, gateSem, List.any_cons, List.any_nil, Bool.or_false, flag, hx]
    exact val_isCol hκ ht hu hM (by omega)
  | 5, _ =>
    simp only [flagGate, gateSem, List.any_map, flag, hx]
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
    refine ⟨fun ⟨k, hk, h⟩ => ?_, fun h => ⟨u, List.mem_range.mpr h, ?_⟩⟩
    · have hk := List.mem_range.mp hk
      rw [Function.comp_apply, val_isCol hκ ht hu hM (by omega), decide_eq_true_iff] at h
      omega
    · rw [Function.comp_apply, val_isCol hκ ht hu hM (by omega)]
      simp
  | 6, _ =>
    simp only [flagGate, gateSem, List.any_map, flag]
    rw [Bool.eq_iff_iff, List.any_eq_true]
    refine ⟨fun ⟨k, hk, h⟩ => ?_, fun h => ?_⟩
    · rw [Function.comp_apply, val_isColBit hκ ht hu hM (List.mem_range.mp hk)] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1 ▸ h.2
    · have hlt : u < d.len := by
        by_contra hlt
        rw [List.getD_eq_default _ _ (by omega)] at h
        exact Bool.false_ne_true h
      refine ⟨u, List.mem_range.mpr hlt, ?_⟩
      rw [Function.comp_apply, val_isColBit hκ ht hu hM hlt, h]
      simp

/-- The number formed by the `c + 9` bits `κ`, `j` and tests. -/
private def code (c κ j : ℕ) (φ : ℕ → Bool) : ℕ :=
  κ + 2 ^ c * (j + 2 ^ 2 * Nat.ofBits fun i : Fin 7 => φ i)

private theorem code_lt {φ : ℕ → Bool} {c : ℕ} (hκ : κ < 2 ^ c) (hj : j < 2 ^ 2) :
    code c κ j φ < 2 ^ (c + 9) := by
  have h := Nat.ofBits_lt_two_pow fun i : Fin 7 => φ i
  have h' : j + 2 ^ 2 * (Nat.ofBits fun i : Fin 7 => φ i) + 1 ≤ 2 ^ 9 := by omega
  rw [Nat.pow_add]
  have := Nat.mul_le_mul_left (2 ^ c) h'
  rw [Nat.mul_add, Nat.mul_one] at this
  unfold code
  omega

private theorem testBit_code {φ : ℕ → Bool} {c i : ℕ} (hκ : κ < 2 ^ c) (hj : j < 2 ^ 2)
    (hi : i < c + 9) : (code c κ j φ).testBit i =
      if i < c then κ.testBit i else if i < c + 2 then j.testBit (i - c) else φ (i - (c + 2)) := by
  rw [code, testBit_field hκ]
  split
  · rfl
  · rw [testBit_field hj]
    by_cases h : i < c + 2
    · rw [ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h, Nat.testBit_ofBits_lt _ _ (by omega)]
      simp only [show i - c - 2 = i - (c + 2) by omega]

variable (hκ : κ < 2 ^ d.c) (ht : t < 2 ^ d.m) (hu : u < 2 ^ d.M) (hj : j < 2 ^ 2)
  (hM : d.len < 2 ^ d.M) (hx : x.length = d.len)

include hκ ht hu hj hM hx

private theorem val_wire {i : ℕ} (b : Bool) (hi : i < d.c + 9) :
    val d x F κ t u j (d.wire b i) =
      ((code d.c κ j (flag x d.m d.M t u)).testBit i == b) := by
  have hn : d.n = d.c + d.m + d.M := rfl
  rw [testBit_code hκ hj hi]
  unfold wire
  split
  · rw [val_lit _ (by omega), getD_kind hκ ‹_›]
  · split
    · rw [val_lit _ (by omega), show d.m + d.M + i = d.n + (i - d.c) by omega,
        getD_pos (by omega)]
    · have hi' : i - (d.c + 2) < 7 := by omega
      cases b
      · rw [ite_eq_right Bool.false_ne_true, val_at at_negFlag hi']
        simp only [gateSem]
        rw [val_flag hκ ht hu hM hx hi']
        cases flag x d.m d.M t u (i - (d.c + 2)) <;> rfl
      · rw [ite_eq_left rfl, val_flag hκ ht hu hM hx hi']
        cases flag x d.m d.M t u (i - (d.c + 2)) <;> rfl

private theorem val_minterm {z : ℕ} (hz : z < 2 ^ (d.c + 9)) :
    val d x F κ t u j (d.b6 + z) =
      decide (z = code d.c κ j (flag x d.m d.M t u)) := by
  have hn : d.n = d.c + d.m + d.M := rfl
  rw [val_at at_minterm hz]
  simp only [minterm, gateSem, List.all_map]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff,
    eq_iff_testBit hz (code_lt hκ hj)]
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · have := h i (List.mem_range.mpr hi)
    rw [Function.comp_apply, val_wire hκ ht hu hj hM hx _ hi, beq_iff_eq] at this
    exact this.symm
  · have hi := List.mem_range.mp hi
    rw [Function.comp_apply, val_wire hκ ht hu hj hM hx _ hi, beq_iff_eq]
    exact (h i hi).symm

private theorem gateSem_func (a : ℕ → Bool) (f : ℕ → Bool) :
    gateSem a (val d x F κ t u j) (d.func f) =
      f (code d.c κ j (flag x d.m d.M t u)) := by
  simp only [func, gateSem, List.any_map]
  rw [Bool.eq_iff_iff, List.any_eq_true]
  refine ⟨fun ⟨z, hz, h⟩ => ?_, fun h => ⟨_, List.mem_filter.mpr
    ⟨List.mem_range.mpr (code_lt hκ hj), h⟩, ?_⟩⟩
  · obtain ⟨hz, hf⟩ := List.mem_filter.mp hz
    rw [Function.comp_apply, val_minterm hκ ht hu hj hM hx (List.mem_range.mp hz),
      decide_eq_true_iff] at h
    exact h ▸ hf
  · rw [Function.comp_apply, val_minterm hκ ht hu hj hM hx (code_lt hκ hj)]
    simp

private theorem val_carry_row {b : ℕ} (hb : b < d.m) :
    val d x F κ t u j (d.b8 + b) = (F d.c (code d.c κ j (flag x d.m d.M t u)) &&
      decide (∀ i < b, t.testBit i = true)) := by
  have hn : d.n = d.c + d.m + d.M := rfl
  rw [val_at at_carry (by omega), carry, ite_eq_left hb]
  simp only [gateSem, List.all_cons, List.all_map]
  have h₀ := (val_at (κ := κ) (t := t) (u := u) (j := j)
    (at_offsets (x := x) (F := F)) (i := 0) (by omega)).trans
    (gateSem_func hκ ht hu hj hM hx _ _)
  rw [Nat.add_zero, Nat.add_zero] at h₀
  rw [h₀]
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · have := h i (List.mem_range.mpr hi)
    rwa [Function.comp_apply, val_input (by omega), getD_row hκ ht (by omega)] at this
  · have hi := List.mem_range.mp hi
    rw [Function.comp_apply, val_input (by omega), getD_row hκ ht (by omega)]
    exact h i hi

private theorem val_carry_col {b : ℕ} (hb : b < d.M) :
    val d x F κ t u j (d.b8 + (d.m + b)) =
      (F (d.c + 1) (code d.c κ j (flag x d.m d.M t u)) &&
        decide (∀ i < b, u.testBit i = true)) := by
  have hn : d.n = d.c + d.m + d.M := rfl
  rw [val_at at_carry (by omega), carry, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  simp only [gateSem, List.all_cons, List.all_map]
  rw [(val_at (κ := κ) (t := t) (u := u) (j := j)
    (at_offsets (x := x) (F := F)) (i := 1) (by omega)).trans
    (gateSem_func hκ ht hu hj hM hx _ _)]
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · have := h i (List.mem_range.mpr hi)
    rwa [Function.comp_apply, val_input (by omega), getD_col hκ ht (by omega)] at this
  · have hi := List.mem_range.mp hi
    rw [Function.comp_apply, val_input (by omega), getD_col hκ ht (by omega)]
    exact h i hi

-- The gates from `b12 + c` on add the carries to the row and the column.
omit hκ ht hu hj hM hx in
private theorem val_sum {b : ℕ} (hb : b < d.m + d.M) :
    val d x F κ t u j (d.b12 + (d.c + b)) =
      ((d.inputs κ t u j).getD (d.c + b) false ^^ val d x F κ t u j (d.b8 + b)) := by
  have hn : d.n = d.c + d.m + d.M := rfl
  have hin : d.c + b < d.n + 2 := by omega
  have hneg := val_lit (d := d) (x := x) (F := F) (κ := κ) (t := t) (u := u) (j := j) false hin
  rw [lit, ite_eq_right Bool.false_ne_true] at hneg
  rw [← Nat.add_assoc, val_at at_sum hb]
  simp only [gateSem, List.any_cons, List.any_nil, Bool.or_false]
  rw [val_at at_noCarry hb, val_at at_flip hb]
  simp only [gateSem, List.all_cons, List.all_nil, Bool.and_true]
  rw [val_at at_negCarry hb, val_input hin, hneg]
  simp only [gateSem]
  cases (d.inputs κ t u j).getD (d.c + b) false <;> cases val d x F κ t u j (d.b8 + b) <;> rfl

omit hκ ht hu hj hM hx in
private theorem index_lt (hκ : κ < 2 ^ d.c) (ht : t < 2 ^ d.m) (hu : u < 2 ^ d.M) :
    d.index κ t u < 2 ^ d.n := by
  have h₁ : t + 2 ^ d.m * u < 2 ^ d.m * 2 ^ d.M := by
    have := Nat.mul_le_mul_left (2 ^ d.m) (Nat.succ_le_of_lt hu)
    rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at this
    omega
  have h₂ := Nat.mul_le_mul_left (2 ^ d.c) (Nat.succ_le_of_lt h₁)
  rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at h₂
  rw [n, Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
  unfold index
  omega

-- Literal `j` of clause `(κ, t, u)` has the kind and polarity that the functions `F` give to `κ`,
-- `j` and the tests of `t` and `u`, and the row and column are shifted by the offsets that they
-- give.
private theorem circ_literal {K : ℕ} (hK : K < 2 ^ d.c)
    (hF : ∀ b < d.c, F b (code d.c κ j (flag x d.m d.M t u)) = K.testBit b) :
    succLiteral (d.circ x F) d.n (d.index κ t u) j =
      (d.index K ((t + (F d.c (code d.c κ j (flag x d.m d.M t u))).toNat) % 2 ^ d.m)
        ((u + (F (d.c + 1) (code d.c κ j (flag x d.m d.M t u))).toNat) % 2 ^ d.M),
        F (d.c + 2) (code d.c κ j (flag x d.m d.M t u))) := by
  have hn : d.n = d.c + d.m + d.M := rfl
  set z := code d.c κ j (flag x d.m d.M t u) with hz
  set t' := (t + (F d.c z).toNat) % 2 ^ d.m with ht'
  set u' := (u + (F (d.c + 1) z).toNat) % 2 ^ d.M with hu'
  have htl : t' < 2 ^ d.m := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hul : u' < 2 ^ d.M := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hbits : ∀ b < d.n, val d x F κ t u j (d.b12 + b) = (d.index K t' u').testBit b := by
    intro b hb
    rw [index, testBit_field hK]
    split
    · rw [val_at at_kind ‹_›, gateSem_func hκ ht hu hj hM hx, hF b ‹_›]
    · rw [show b = d.c + (b - d.c) by omega, Nat.add_sub_cancel_left, val_sum (by omega),
        testBit_field htl]
      split
      · rw [getD_row hκ ht ‹_›, val_carry_row hκ ht hu hj hM hx ‹_›, ht',
          testBit_add_toNat_mod _ ‹_›]
      · rw [show d.c + (b - d.c) = d.c + d.m + (b - d.c - d.m) by omega,
          getD_col hκ ht (by omega), show b - d.c = d.m + (b - d.c - d.m) by omega,
          val_carry_col hκ ht hu hj hM hx (by omega), Nat.add_sub_cancel_left, hu',
          testBit_add_toNat_mod _ (by omega)]
  have hpol : val d x F κ t u j (d.b12 + d.n) = F (d.c + 2) z :=
    (val_at at_polarity (i := 0) one_pos).trans (gateSem_func hκ ht hu hj hM hx _ _)
  have houts : s3CircuitOutputs (d.circ x F) (d.inputs κ t u j) (d.n + 1) d.n =
      (List.range (d.n + 1)).map fun b => val d x F κ t u j (d.b12 + b) := by
    apply List.ext_getElem?
    intro b
    rw [s3CircuitOutputs, length_s3CircuitEval, length_circ, List.getElem?_drop,
      Nat.add_sub_cancel, List.getElem?_map]
    by_cases hb : b < d.n + 1
    · have hl : d.b12 + b < (s3CircuitEval (d.circ x F) (d.inputs κ t u j) d.n).length := by
        rw [length_s3CircuitEval, length_circ]
        omega
      rw [List.getElem?_range hb, List.getElem?_eq_getElem hl, Option.map_some, val, gateVal,
        List.getD_eq_getElem _ _ hl]
    · rw [List.getElem?_eq_none (by rw [length_s3CircuitEval, length_circ]; omega),
        List.getElem?_eq_none (by simpa using hb)]
      rfl
  have houts' : s3CircuitOutputs (d.circ x F)
      (s3BitsOf (d.index κ t u) d.n ++ s3BitsOf j 2) (d.n + 1) d.n = _ := houts
  rw [succLiteral, houts']
  refine Prod.ext ?_ ?_
  · simp only
    rw [← List.map_take, List.take_range, Nat.min_eq_left (Nat.le_succ _),
      List.map_congr_left (fun b hb => hbits b (List.mem_range.mp hb)), s3BitsToNum_testBit,
      Nat.mod_eq_of_lt (index_lt hK htl hul)]
  · simp only
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, hpol]

end Values

/-! ### The described formula -/

-- The functions of the `c + 9` bits `κ`, `j` and tests that give the literals of `cl`.
@[expose] def table (c : ℕ) (cl : ℕ → ℕ → (Fin 7 → Bool) → Lit) (k z : ℕ) : Bool :=
  let l := cl (z % 2 ^ c) (z / 2 ^ c % 2 ^ 2) fun i => z.testBit (c + 2 + i)
  if k < c then l.1.testBit k else if k = c then l.2.1 else if k = c + 1 then l.2.2.1 else l.2.2.2

private theorem lit_code {cl : ℕ → ℕ → (Fin 7 → Bool) → Lit} {c κ j : ℕ} {φ : ℕ → Bool}
    (hκ : κ < 2 ^ c) (hj : j < 2 ^ 2) :
    (cl (code c κ j φ % 2 ^ c) (code c κ j φ / 2 ^ c % 2 ^ 2)
      fun i => (code c κ j φ).testBit (c + 2 + i)) = cl κ j fun i => φ i := by
  have h₁ : code c κ j φ % 2 ^ c = κ := by
    rw [code, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hκ]
  have h₂ : code c κ j φ / 2 ^ c % 2 ^ 2 = j := by
    rw [code, Nat.add_mul_div_left _ _ (Nat.two_pow_pos c), Nat.div_eq_of_lt hκ, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  rw [h₁, h₂]
  congr 1
  funext i
  rw [testBit_code hκ hj (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    Nat.add_sub_cancel_left]

private theorem table_code {cl : ℕ → ℕ → (Fin 7 → Bool) → Lit} {c κ j k : ℕ} {φ : ℕ → Bool}
    (hκ : κ < 2 ^ c) (hj : j < 2 ^ 2) : table c cl k (code c κ j φ) =
      if k < c then (cl κ j fun i => φ i).1.testBit k
        else if k = c then (cl κ j fun i => φ i).2.1
          else if k = c + 1 then (cl κ j fun i => φ i).2.2.1 else (cl κ j fun i => φ i).2.2.2 := by
  simp only [table, lit_code hκ hj]

private theorem div_mod_index {κ t u : ℕ} (hκ : κ < 2 ^ d.c) (ht : t < 2 ^ d.m) :
    d.index κ t u % 2 ^ d.c = κ ∧ d.index κ t u / 2 ^ d.c % 2 ^ d.m = t ∧
      d.index κ t u / 2 ^ d.c / 2 ^ d.m = u := by
  have h : d.index κ t u / 2 ^ d.c = t + 2 ^ d.m * u := by
    rw [index, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hκ, Nat.zero_add]
  refine ⟨by rw [index, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hκ], ?_, ?_⟩
  · rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  · rw [h, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ht, Nat.zero_add]

private theorem exists_index {i : ℕ} (hi : i < 2 ^ d.n) :
    ∃ κ < 2 ^ d.c, ∃ t < 2 ^ d.m, ∃ u < 2 ^ d.M, d.index κ t u = i := by
  refine ⟨i % 2 ^ d.c, Nat.mod_lt _ (Nat.two_pow_pos _), i / 2 ^ d.c % 2 ^ d.m,
    Nat.mod_lt _ (Nat.two_pow_pos _), i / 2 ^ d.c / 2 ^ d.m, ?_, ?_⟩
  · rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    refine hi.trans_eq ?_
    rw [n, Nat.pow_add, Nat.pow_add]
    ring
  · rw [index, Nat.mod_add_div, Nat.mod_add_div]

-- The formula described by `circ` is satisfiable exactly when the local clause system is.
theorem satisfiable_circ_iff {cl : ℕ → ℕ → (Fin 7 → Bool) → Lit}
    (hcl : ∀ κ j φ, (cl κ j φ).1 < 2 ^ d.c) (hM : d.len < 2 ^ d.M) (hx : x.length = d.len) :
    (∃ σ : ℕ → Bool, ∀ i < 2 ^ d.n, succClauseSat (d.circ x (table d.c cl)) d.n σ i) ↔
      LocalSat cl x d.c d.m d.M := by
  have key {κ t u j : ℕ} (hκ : κ < 2 ^ d.c) (ht : t < 2 ^ d.m) (hu : u < 2 ^ d.M) (hj : j < 3) :
      succLiteral (d.circ x (table d.c cl)) d.n (d.index κ t u) j =
        (d.index (cl κ j fun i => flag x d.m d.M t u i).1
          ((t + (cl κ j fun i => flag x d.m d.M t u i).2.1.toNat) % 2 ^ d.m)
          ((u + (cl κ j fun i => flag x d.m d.M t u i).2.2.1.toNat) % 2 ^ d.M),
          (cl κ j fun i => flag x d.m d.M t u i).2.2.2) := by
    have hj' : j < 2 ^ 2 := by omega
    rw [circ_literal hκ ht hu hj' hM hx (hcl κ j fun i => flag x d.m d.M t u i) fun b hb => by
      rw [table_code hκ hj', ite_eq_left hb]]
    simp only [table_code hκ hj', lt_irrefl, Nat.not_lt.mpr (Nat.le_add_right d.c _), ite_true,
      ite_false, Nat.add_eq_left, Nat.add_left_cancel_iff, one_ne_zero, two_ne_zero,
      OfNat.ofNat_ne_one]
  constructor
  · rintro ⟨σ, h⟩
    refine ⟨fun κ t u => σ (d.index κ t u), fun κ hκ t ht u hu => ?_⟩
    obtain ⟨j, hj, hs⟩ := h _ (index_lt hκ ht hu)
    rw [key hκ ht hu hj] at hs
    exact ⟨j, hj, hs⟩
  · rintro ⟨σ, h⟩
    refine ⟨fun v => σ (v % 2 ^ d.c) (v / 2 ^ d.c % 2 ^ d.m) (v / 2 ^ d.c / 2 ^ d.m),
      fun i hi => ?_⟩
    obtain ⟨κ, hκ, t, ht, u, hu, rfl⟩ := exists_index hi
    obtain ⟨j, hj, hs⟩ := h κ hκ t ht u hu
    refine ⟨j, hj, ?_⟩
    rw [key hκ ht hu hj]
    obtain ⟨h₁, h₂, h₃⟩ := div_mod_index (d := d)
      (u := (u + (cl κ j fun i => flag x d.m d.M t u i).2.2.1.toNat) % 2 ^ d.M)
      (hcl κ j fun i => flag x d.m d.M t u i)
      (Nat.mod_lt (t + (cl κ j fun i => flag x d.m d.M t u i).2.1.toNat) (Nat.two_pow_pos d.m))
    simp only
    rw [h₁, h₂, h₃]
    exact hs

end Dims

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete.Internal
