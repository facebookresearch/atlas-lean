/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SparseTable
public import CSLibExt.Computability.Machines.WordRAM
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Log

/-!
# Sparse tables returning the first minimizing index

Tag each array value with its original index. The existing sparse table takes minima of
these pairs in lexicographic order. A separate array stores the floor logarithm for every
possible query length.

## Cost model

`TimeM` counts constant-size groups of word operations. The input is a random-access array.
Values occupy a bounded number of words and have constant-time comparison. A tag adds one
index word. Use preallocated arrays with word-sized indices and addresses. During construction
charge once per input tag, row header, stored pair and logarithm slot. This allows a fixed
number of reads, comparisons, writes and index operations per group. In particular, each
higher row uses two reads and a minimum per pair. A shifted copy of the preceding row, if
materialized, has the length of the new row and fits the same per-pair budget. The last
logarithm gives the top level number. Each row setup covers a shift for the block width,
including the last build step whose next row is empty.

The counters describe the array algorithm. They do not measure Lean runtime or certify a
compiled instruction sequence.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.SparseTable

open Cslib.Computability.Machines.WordRAM

variable {α : Type*}

/-- The input values paired with their original zero-based indices, ordered by value first. -/
def indexed (xs : Array α) : List (α ×ₗ ℕ) :=
  List.ofFn fun i : Fin xs.size => toLex (xs[i], i.val)

/-- The pairs in the slice starting at `a` of length `b - a` come from precisely the
original array positions in the half-open interval `[a,b)`. -/
theorem mem_indexed_slice_iff {xs : Array α} {a b : ℕ} {p : α ×ₗ ℕ} :
    p ∈ ((indexed xs).drop a).take (b - a) ↔
      ∃ i : Fin xs.size, a ≤ i.val ∧ i.val < b ∧ p = toLex (xs[i], i.val) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have h := hj
    simp only [List.length_take, List.length_drop, indexed, List.length_ofFn] at h
    refine ⟨⟨a + j, by omega⟩, Nat.le_add_right _ _, by change a + j < b; omega, ?_⟩
    simp only [List.getElem_take, List.getElem_drop, indexed, List.getElem_ofFn]
  · rintro ⟨i, ha, hb, rfl⟩
    refine ⟨i.val - a, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop, indexed, List.length_ofFn]
      omega
    simp only [List.getElem_take, List.getElem_drop, indexed, List.getElem_ofFn]
    simp [Nat.add_sub_of_le ha]

/-- Precompute floor logarithms for lengths through `m`, with a padding zero at index zero.
Charge one group per slot, including the shift, lookup and increment for lengths above one. -/
def logTable : ℕ → TimeM ℕ (Array ℕ)
  | 0 => ⟨#[0], 1⟩
  | m + 1 =>
    let g := logTable m
    let k := if m = 0 then 0 else (g.ret[(m + 1) >>> 1]?).getD 0 + 1
    ⟨g.ret.push k, g.time + 1⟩

/-- The length table uses `m + 1` charges and slots. Its entry at each `t ≤ m` is `t.log2`,
including the padding at zero. -/
theorem logTable_spec (m : ℕ) :
    (logTable m).time = m + 1 ∧ (logTable m).ret.size = m + 1 ∧
      ∀ t ≤ m, (logTable m).ret[t]? = some t.log2 := by
  induction m with
  | zero =>
    refine ⟨rfl, rfl, fun t ht => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero ht
    rfl
  | succ m ih =>
    obtain ⟨htime, hsize, hget⟩ := ih
    rw [logTable]
    simp only [htime, Array.size_push, hsize, Array.getElem?_push, true_and]
    intro t ht
    split
    · subst t
      by_cases h : m = 0
      · subst m
        rfl
      · have hn : (m + 1) >>> 1 ≠ 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
        have hle : (m + 1) >>> 1 ≤ m := by rw [Nat.shiftRight_eq_div_pow]; omega
        rw [ite_eq_right h, hget _ hle, Nat.log2_eq_succ_log2_shiftRight hn]
        rfl
    · exact hget t (by omega)

variable [LinearOrder α]

private theorem query_indexed {xs : Array α} {a b : ℕ} (hab : a < b) (hb : b ≤ xs.size) :
    ∃ i : Fin xs.size, (build (indexed xs)).query a b = some (toLex (xs[i], i.val)) ∧
      a ≤ i.val ∧ i.val < b ∧ ∀ j : Fin xs.size, a ≤ j.val → j.val < b →
        xs[i] ≤ xs[j] ∧ (xs[i] = xs[j] → i.val ≤ j.val) := by
  have bound : b ≤ (build (indexed xs)).data.toList.length := by simpa [indexed] using hb
  rw [query_eq_of_valid (build_valid _) bound, build_data_toList]
  cases h : (((indexed xs).drop a).take (b - a)).min? with
  | none =>
    have empty := congrArg List.length (List.min?_eq_none_iff.mp h)
    simp only [List.length_take, List.length_drop, indexed, List.length_ofFn,
      List.length_nil] at empty
    omega
  | some p =>
    obtain ⟨hp, hmin⟩ := List.min?_eq_some_iff.mp h
    obtain ⟨i, ia, ib, rfl⟩ := mem_indexed_slice_iff.mp hp
    refine ⟨i, rfl, ia, ib, fun j ja jb => ?_⟩
    exact Prod.Lex.toLex_le_toLex'.mp
      (hmin _ (mem_indexed_slice_iff.mpr ⟨j, ja, jb, rfl⟩))

/-- Build the logarithm table and use its last entry to set the top level. Each
`buildStep` charges for the row header and every cell in the row it stores, in
addition to the initial charge for tagging the input and computing logarithms. -/
def preprocess (xs : Array α) : TimeM ℕ (SparseTable (α ×ₗ ℕ) × Array ℕ) :=
  let data := (indexed xs).toArray
  let logs := logTable xs.size
  let top := (logs.ret[xs.size]?).getD 0
  let init : TimeM ℕ (Array (α ×ₗ ℕ) × Array (Array (α ×ₗ ℕ))) := ⟨(data, #[]), 0⟩
  let rows := (List.range (top + 1)).foldl (fun s k =>
    ⟨buildStep s.ret k, s.time + 1 + s.ret.1.size⟩) init
  ⟨(⟨data, rows.ret.2⟩, logs.ret), xs.size + logs.time + rows.time⟩

private theorem preprocess_eq (xs : Array α) :
    let tab := build (indexed xs)
    let logs := logTable xs.size
    preprocess xs = ⟨(tab, logs.ret), xs.size + logs.time +
      (tab.levels.size + (tab.levels.toList.map Array.size).sum)⟩ := by
  let charge := fun s : Array (α ×ₗ ℕ) × Array (Array (α ×ₗ ℕ)) =>
    (⟨s, s.2.size + (s.2.toList.map Array.size).sum⟩ : TimeM ℕ _)
  have h := List.foldl_hom charge (g₁ := buildStep)
    (g₂ := fun s k => ⟨buildStep s.ret k, s.time + 1 + s.ret.1.size⟩)
    (init := ((indexed xs).toArray, #[])) (l := List.range (xs.size.log2 + 1)) (by
      intro s k
      refine TimeM.ext rfl ?_
      simp [charge, buildStep]
      omega)
  have heq : (indexed xs).length = xs.size := by simp [indexed]
  simp only [preprocess, (logTable_spec xs.size).2.2 _ le_rfl, Option.getD_some, build, heq]
  simp only [List.size_toArray, List.length_nil, List.map_nil, List.sum_nil, add_zero, charge] at h
  rw [h]

/-- The timed construction returns the usual `SparseTable.build` on indexed values and
the length array computed by `logTable`. -/
theorem preprocess_ret (xs : Array α) :
    (preprocess xs).ret = (build (indexed xs), (logTable xs.size).ret) := by
  rw [preprocess_eq]

/-- On a nonempty interval, read the precomputed logarithm, take two blocks of the same
length anchored at the endpoints, and return the index of the smaller pair. Each entry
lookup includes its row access. This operation assumes the input bounds are valid. -/
def queryIndex (p : SparseTable (α ×ₗ ℕ) × Array ℕ) (a b : ℕ) : TimeM ℕ (Option ℕ) := do
  let len ← (⟨b - a, 1⟩ : TimeM ℕ ℕ)
  let k ← (⟨(p.2[len]?).getD 0, 1⟩ : TimeM ℕ ℕ)
  let width ← (⟨1 <<< k, 1⟩ : TimeM ℕ ℕ)
  let start ← (⟨b - width, 1⟩ : TimeM ℕ ℕ)
  let left := p.1.entry k a
  let right := p.1.entry k start
  TimeM.tick 2
  let best := omin left right
  TimeM.tick 1
  ⟨best.map (fun z => (ofLex z).2), 1⟩

/-- For a nonempty interval of length at most `m`, replacing the logarithm in
`SparseTable.query` by a lookup in the length table preserves the returned index. -/
theorem queryIndex_eq_query (tab : SparseTable (α ×ₗ ℕ)) {m a b : ℕ} (h : a < b)
    (hlen : b - a ≤ m) :
    (queryIndex (tab, (logTable m).ret) a b).ret =
      (tab.query a b).map (fun z => (ofLex z).2) := by
  simp [queryIndex, (logTable_spec m).2.2 _ hlen, Nat.one_shiftLeft, query, h.not_ge]

/-- With preprocessed data and `a < b ≤ xs.size`, a query costs eight constant-size
groups of operations. Its result is the least original index attaining the minimum on
the half-open interval `[a,b)`. -/
theorem queryIndex_spec (xs : Array α) {a b : ℕ} (hab : a < b) (hb : b ≤ xs.size) :
    let q := queryIndex (preprocess xs).ret a b
    q.time = 8 ∧ ∃ i : Fin xs.size, q.ret = some i.val ∧ a ≤ i.val ∧ i.val < b ∧
      ∀ j : Fin xs.size, a ≤ j.val → j.val < b →
        xs[i] ≤ xs[j] ∧ (xs[i] = xs[j] → i.val ≤ j.val) := by
  obtain ⟨i, hi, hmin⟩ := query_indexed hab hb
  refine ⟨rfl, i, ?_, hmin⟩
  rw [preprocess_ret, queryIndex_eq_query _ hab (by omega), hi]
  rfl

/-- The preprocessed rows have one entry for each fitting block. In order from level zero
through `⌊log₂ m⌋`, their sizes are `m + 1 - 2 ^ k` for input length `m`. This applies
`build_levels_toList_map` and `level_length` to the indexed input. -/
theorem preprocess_level_sizes (xs : Array α) :
    ((preprocess xs).ret.1.levels.toList.map Array.size) =
      (List.range (xs.size.log2 + 1)).map (fun k => xs.size + 1 - 2 ^ k) := by
  have h := congrArg (List.map List.length) (build_levels_toList_map (indexed xs))
  simpa [preprocess_ret, Function.comp_def, level_length, indexed] using h

private theorem preprocessing_bound (xs : Array α) (hm : 0 < xs.size) :
    (preprocess xs).time ≤ 7 * (xs.size * (xs.size + 1).log2) := by
  let m := xs.size
  let sizes := (preprocess xs).ret.1.levels.toList.map Array.size
  have hlen : sizes.length = m.log2 + 1 := by simp [sizes, preprocess_level_sizes, m]
  have hsum : sizes.sum ≤ sizes.length * m := by
    refine List.sum_le_length_nsmul sizes m ?_
    intro n hn
    unfold sizes at hn
    rw [preprocess_level_sizes] at hn
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hn
    have := Nat.two_pow_pos k
    dsimp [m]
    omega
  have hlog : m.log2 ≤ (m + 1).log2 := by
    simp only [Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.le_succ m)
  have hpos : 1 ≤ (m + 1).log2 := (Nat.le_log2 (by omega)).mpr (by simp; omega)
  have hrows : sizes.length * m ≤ 2 * (m * (m + 1).log2) := by
    rw [← Nat.mul_assoc, Nat.mul_right_comm 2]
    exact Nat.mul_le_mul_right m (by omega)
  have hm' : m ≤ m * (m + 1).log2 := Nat.le_mul_of_pos_right m hpos
  have hlen' : sizes.length ≤ sizes.length * m := Nat.le_mul_of_pos_right _ hm
  have htime : (preprocess xs).time = m + (m + 1) + sizes.length + sizes.sum := by
    simp only [sizes, m, preprocess_eq, (logTable_spec xs.size).1, List.length_map,
      Array.length_toList, Nat.add_assoc]
  change (preprocess xs).time ≤ 7 * (m * (m + 1).log2)
  omega

/-- For a nonempty input of length `m`, the preprocessing charge equals the number of
stored slots. With constant-width entries, constant-time comparisons and addressable
arrays, budget a fixed `c` words per slot and `c` word operations per group. The space
and preprocessing time budgets are bounded by `7 c m ⌊log₂(m+1)⌋`. Each query with
`a < b ≤ m` costs `8 c` under this convention. See `queryIndex_spec` for the result.

Source: M. A. Bender and M. Farach-Colton,
[The LCA Problem Revisited](https://www3.cs.stonybrook.edu/~bender/newpub/BenderFa00-lca.pdf),
*LATIN 2000*, §3, “A Faster RMQ Algorithm” (not read; unverified).

The length table replaces a most-significant-bit computation at query time. -/
theorem preprocess_cost (xs : Array α) (hm : 0 < xs.size) (c : ℕ) :
    let p := preprocess xs
    let slots := p.ret.1.data.size + p.ret.2.size + p.ret.1.levels.size +
      (p.ret.1.levels.toList.map Array.size).sum
    p.time = slots ∧ c * p.time ≤ c * (7 * (xs.size * (xs.size + 1).log2)) ∧
      ∀ a b : ℕ, a < b → b ≤ xs.size → c * (queryIndex p.ret a b).time = c * 8 := by
  refine ⟨?_, Nat.mul_le_mul_left c (preprocessing_bound xs hm), fun a b ha hb => ?_⟩
  · have hdata : (build (indexed xs)).data.size = xs.size := by
      rw [← Array.length_toList, build_data_toList]
      simp [indexed]
    simp only [preprocess_eq, hdata, (logTable_spec xs.size).1, (logTable_spec xs.size).2.1,
      Nat.add_assoc]
  · exact congrArg (c * ·) (queryIndex_spec xs ha hb).1

/-- If the slots counted by preprocessing fit in the address space at `c ≥ 1` words
each, then the length of the array fits in one word. For every positive length up to
that bound, the word-RAM shifts for the log table and for the block width are exact. -/
theorem word_shifts (xs : Array α) {w c : ℕ} (hc : 0 < c)
    (hfit : c * (preprocess xs).time ≤ 2 ^ w) :
    xs.size < 2 ^ w ∧ ∀ t, 0 < t → t ≤ xs.size →
      (Op.shr.eval (BitVec.ofNat w t) (BitVec.ofNat w 1)).toNat = t >>> 1 ∧
      (Op.shl.eval (BitVec.ofNat w 1) (BitVec.ofNat w t.log2)).toNat = 2 ^ t.log2 := by
  have hs : xs.size < (preprocess xs).time := by
    simp only [preprocess_eq, (logTable_spec xs.size).1]
    omega
  have hm := hs.trans_le ((Nat.le_mul_of_pos_left _ hc).trans hfit)
  refine ⟨hm, fun t ht htm => ?_⟩
  have htw := htm.trans_lt hm
  have one : 1 < 2 ^ w := by omega
  have hk : t.log2 < w := (Nat.log2_lt ht.ne').mpr htw
  have kw : t.log2 < 2 ^ w := hk.trans Nat.lt_two_pow_self
  have fits := (Nat.log2_self_le ht.ne').trans_lt htw
  constructor
  · simp only [Op.eval_shr, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt htw, Nat.mod_eq_of_lt one]
  · simp only [Op.eval_shl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt kw, ite_eq_left hk,
      BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt one, Nat.one_shiftLeft, Nat.mod_eq_of_lt fits]

end Cslib.Algorithms.Lean.SparseTable
