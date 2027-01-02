/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.StringMatching.SubstringComplexity
public import CSLibExt.Computability.Machines.WordRAM
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Nth

/-!
# Random access in block trees bounded by substring complexity

A nonempty string of length `n` and substring complexity `δ` (`substringComplexity`), whose letters
are machine words, can be stored in `O(δ * max 1 (log (n / δ)))` words so that one fixed word-RAM
program (`blockTreeAccess`) reads the letter at any position in `O(max 1 (log (n / δ)))`
instructions (`exists_blockTree_access`).

The representation is a block tree with block lengths `2 ^ K, 2 ^ (K - 1), …, 1`, where `K` is
about `log₂ (n / δ)`.

* A block of length `h` is marked if one of the two windows of length `2 * h` formed by it and a
  neighbouring block does not occur earlier in the string. The `h` windows of length `3 * h` that
  start less than `h` positions before such a window are first occurrences too. They are distinct,
  so there are at most `3 * δ + O(1)` such windows and `O(δ)` marked blocks for each length.
* The leftmost occurrence of a block of length `h` lies inside two consecutive marked blocks of
  length `h`, or in one of them. So level `i` of the tree only has to store, for each half of a
  marked block, the position of its leftmost occurrence in the concatenation of the marked blocks of
  level `i + 1`. The last level stores the letters of the marked blocks of length one.
* A query follows one pointer for each level, with a constant number of instructions.

In memory, cell `0` holds half the block length of the first level, rounded down. The levels
follow in arrays of equal length, each preceded by a cell with the address of the next one, and the
letters come last. If this takes more than `n + 1` cells, the memory holds a zero followed by the
string itself instead, which is a tree without levels. So words of `w` bits with `n < 2 ^ w` can
address every cell.
-/

public section

namespace Cslib.CombinatoricsOnWords

open Cslib.Computability.Machines.WordRAM

/-! ### The access program -/

/-- **The access program of a block tree.** A word-RAM program of $16$ instructions, whose input $x$
is in register $0$. It loads cell $0$ into register $2$, called $h$, and sets register $3$, called
$B$, to $1$. As long as $h \ne 0$, it replaces $x$ by the content of cell
$B + \lfloor x/h\rfloor + 1$ plus $x \bmod h$, then $B$ by the content of cell $B$, and then $h$ by
$\lfloor h/2\rfloor$. Once $h = 0$ it loads cell $B + x$ into register $0$ and halts. Register $1$
holds the constant $1$ and register $4$ intermediate values, and no cell is written.

For a word width $w \ge 1$ all sums are taken modulo $2^w$, and a load from an address outside the
memory fails. The program reads the letters of a string when the memory holds a block tree of that
string, as in `exists_blockTree_access`; for other memory contents nothing is claimed. -/
@[expose] def blockTreeAccess : List Instruction :=
  [ .literal 2 0,            -- 0: address of the header
    .load 2 2,               -- 1: half the block length, or 0 at the last level
    .literal 1 1,            -- 2: the constant one
    .literal 3 1,            -- 3: address of the current level
    .branch 2 14 5,          -- 4: leave the loop at the last level
    .compute 4 .div 0 2,     -- 5: number of the half block
    .compute 4 .add 4 3,     -- 6: add the address of the level
    .compute 4 .add 4 1,     -- 7: skip the cell with the address of the next level
    .load 4 4,               -- 8: the pointer of the half block
    .compute 0 .mod 0 2,     -- 9: offset in the half block
    .compute 0 .add 4 0,     -- 10: position at the next level
    .load 3 3,               -- 11: address of the next level
    .compute 2 .shr 2 1,     -- 12: halve the block length
    .branch 1 4 4,           -- 13: repeat
    .compute 0 .add 3 0,     -- 14: address of the letter
    .load 0 0 ]              -- 15: the letter

/-- From program position `4`, if register `1` holds one, register `2` is not zero, and
`x / h + B + 1`, computed with registers `0`, `2` and `3`, is the address of the cell `a`, then five
instructions load the cell `a` into register `4` and reach program position `9`. -/
private theorem access_look {w S : ℕ} (reg : ℕ → BitVec w) (mem : Fin S → BitVec w) (t : ℕ)
    (one : reg 1 = 1#w) (more : reg 2 ≠ 0#w) (a : Fin S)
    (ha : (reg 0 / reg 2 + reg 3 + 1#w).toNat = a.val) :
    runExact blockTreeAccess (t + 5) ⟨4, reg, mem⟩ = runExact blockTreeAccess t ⟨9,
      Function.update reg 4 (mem a), mem⟩ := by
  have hdiv : BitVec.ofNat w ((reg 0).toNat / (reg 2).toNat) = reg 0 / reg 2 := by
    rw [← BitVec.toNat_udiv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp [runExact_succ, blockTreeAccess, step_branch, step_compute, step_load, more, one, ha,
    hdiv, -BitVec.toNat_add, -BitVec.toNat_udiv]

/-- From program position `9`, if register `1` holds one and register `3` the address of the cell
`b`, then five instructions put the sum of register `4` and `x % h`, for the contents `x` and `h` of
registers `0` and `2`, into register `0`, load the cell `b` into register `3`, shift register `2`
to the right by one bit, and return to program position `4`. -/
private theorem access_move {w S : ℕ} (reg : ℕ → BitVec w) (mem : Fin S → BitVec w) (t : ℕ)
    (one : reg 1 = 1#w) (b : Fin S) (hb : (reg 3).toNat = b.val) :
    runExact blockTreeAccess (t + 5) ⟨9, reg, mem⟩ = runExact blockTreeAccess t ⟨4,
      Function.update (Function.update (Function.update reg 0 (reg 4 + reg 0 % reg 2))
        3 (mem b)) 2 (reg 2 >>> (1#w).toNat), mem⟩ := by
  have hmod : BitVec.ofNat w ((reg 0).toNat % (reg 2).toNat) = reg 0 % reg 2 := by
    rw [← BitVec.toNat_umod, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp [runExact_succ, blockTreeAccess, step_branch, step_compute, step_load, one, hb, hmod]

/-- From program position `4`, if register `2` is zero and the sum of registers `3` and `0` is the
address of the cell `a`, then the program halts after three instructions, with the cell `a` in
register `0`. -/
private theorem access_exit {w S : ℕ} (reg : ℕ → BitVec w) (mem : Fin S → BitVec w)
    (done : reg 2 = 0#w) (a : Fin S) (ha : (reg 3 + reg 0).toNat = a.val) :
    runExact blockTreeAccess 3 ⟨4, reg, mem⟩ =
      some ⟨16, Function.update reg 0 (mem a), mem⟩ := by
  simp [runExact_succ, runExact_zero, blockTreeAccess, step_branch, step_compute, step_load, done,
    ha, -BitVec.toNat_add]

/-- If the memory has a cell, then the first four instructions load cell `0` into register `2`, set
registers `1` and `3` to one, and reach program position `4`. -/
private theorem access_start {w S : ℕ} (reg : ℕ → BitVec w) (mem : Fin S → BitVec w) (t : ℕ)
    (hS : 0 < S) :
    runExact blockTreeAccess (t + 4) ⟨0, reg, mem⟩ = runExact blockTreeAccess t ⟨4,
      Function.update (Function.update (Function.update reg 2 (mem ⟨0, hS⟩)) 1 1#w) 3 1#w,
      mem⟩ := by
  simp [runExact_succ, blockTreeAccess, step_literal, step_load, hS]

/-- Let `S ≤ 2 ^ w`, and let `x 0, …, x K` be numbers below `2 ^ w`. Suppose that cell `0` holds
`2 ^ K / 2`; that for `i < K` the cell `1 + i * (W + 1)` holds the address `1 + (i + 1) * (W + 1)`,
and that, with `h = 2 ^ (K - i) / 2`, the cell with address `x i / h + (1 + i * (W + 1)) + 1`
holds a number whose sum with `x i % h` is `x (i + 1)`; and that the cell `1 + K * (W + 1) + x K`
holds `a`, all these cells being among the `S` cells of the memory. Started with `x 0` in register
`0`, the access program halts after `10 * K + 7` instructions with `a` in register `0` and the
memory unchanged. -/
private theorem access_run {w S K W : ℕ} {mem : Fin S → BitVec w} {x : ℕ → ℕ} {a : BitVec w}
    (hS : S ≤ 2 ^ w) (hx : ∀ i ≤ K, x i < 2 ^ w)
    (head : ∃ h : 0 < S, (mem ⟨0, h⟩).toNat = 2 ^ K / 2)
    (link : ∀ i < K, ∃ h : 1 + i * (W + 1) < S, (mem ⟨_, h⟩).toNat = 1 + (i + 1) * (W + 1))
    (pointer : ∀ i < K, ∃ h : x i / (2 ^ (K - i) / 2) + (1 + i * (W + 1)) + 1 < S,
      (mem ⟨_, h⟩).toNat + x i % (2 ^ (K - i) / 2) = x (i + 1))
    (leaf : ∃ h : 1 + K * (W + 1) + x K < S, mem ⟨_, h⟩ = a)
    (reg : ℕ → BitVec w) (hreg : (reg 0).toNat = x 0) :
    ∃ s, runExact blockTreeAccess (10 * K + 7) ⟨0, reg, mem⟩ = some s ∧ s.reg 0 = a ∧
      s.mem = mem := by
  obtain ⟨hS0, head⟩ := head
  obtain ⟨hleaf, leaf⟩ := leaf
  have hw : (1#w).toNat = 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have loop (d : ℕ) : ∀ i, i + d = K → ∀ reg : ℕ → BitVec w, reg 1 = 1#w →
      (reg 2).toNat = 2 ^ (K - i) / 2 → (reg 3).toNat = 1 + i * (W + 1) →
      (reg 0).toNat = x i →
      ∃ s, runExact blockTreeAccess (10 * d + 3) ⟨4, reg, mem⟩ = some s ∧ s.reg 0 = a ∧
        s.mem = mem := by
    induction d with
    | zero =>
      rintro i rfl reg - h2 h3 h0
      simp only [add_zero, Nat.sub_self] at h2 hleaf leaf ⊢
      refine ⟨_, access_exit reg mem (BitVec.eq_of_toNat_eq (by simp [h2])) ⟨_, hleaf⟩ ?_,
        ?_, rfl⟩
      · rw [BitVec.toNat_add, h3, h0]
        exact Nat.mod_eq_of_lt (by omega)
      · simpa using leaf
    | succ d ih =>
      intro i hi reg h1 h2 h3 h0
      obtain ⟨ha, pa⟩ := pointer i (by omega)
      obtain ⟨hb, pb⟩ := link i (by omega)
      have pow : 2 ^ (K - i) = 2 * 2 ^ (K - (i + 1)) := by
        rw [← pow_succ', show K - (i + 1) + 1 = K - i by omega]
      have half : 2 ^ (K - i) / 2 = 2 ^ (K - (i + 1)) := by omega
      have h2pos : reg 2 ≠ 0#w := fun h ↦ (Nat.two_pow_pos (K - (i + 1))).ne' (by
        rw [← half, ← h2, h]; simp)
      have look := access_look reg mem (10 * d + 3 + 5) h1 h2pos ⟨_, ha⟩ (by
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_udiv, hw, h0, h2, h3,
          Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)])
      have move := access_move (Function.update reg 4 (mem ⟨_, ha⟩)) mem (10 * d + 3)
        (by simpa using h1) ⟨_, hb⟩ (by simpa using h3)
      rw [show 10 * (d + 1) + 3 = 10 * d + 3 + 5 + 5 by ring, look, move]
      refine ih (i + 1) (by omega) _ (by simp [h1]) ?_ (by simpa using pb) ?_
      · change (reg 2 >>> (1#w).toNat).toNat = _
        rw [BitVec.toNat_ushiftRight, h2, hw, Nat.shiftRight_one, half]
      · change (mem ⟨_, ha⟩ + reg 0 % reg 2).toNat = _
        rw [BitVec.toNat_add, BitVec.toNat_umod, h0, h2, pa]
        exact Nat.mod_eq_of_lt (hx _ (by omega))
  rw [show 10 * K + 7 = 10 * K + 3 + 4 by ring, access_start reg mem _ hS0]
  refine loop K 0 (Nat.zero_add K) _ (by simp) ?_ ?_ ?_
  · simpa using head
  · simpa using hw
  · simpa using hreg

/-! ### Leftmost occurrences and marked blocks -/

/-- The windows of length `len` of `T` that start at `a` and `b` agree, where all positions behind
the end of `T` hold the same blank, which is not a letter. -/
private def Same {α : Type*} (T : List α) (len a b : ℕ) : Prop :=
  ∀ r < len, T[a + r]? = T[b + r]?

/-- The window of `T` formed by the blocks `j` and `j + 1` of length `h`, filled up with blanks
behind the end of `T`, has no occurrence that starts before position `j * h`. -/
private def Fresh {α : Type*} (T : List α) (h j : ℕ) : Prop :=
  ∀ s < j * h, ¬Same T (2 * h) s (j * h)

/-- The block `j` of length `h` of `T` is marked if the window formed by the blocks `j` and `j + 1`
is fresh, or `j ≥ 1` and the window formed by the blocks `j - 1` and `j` is. -/
private def Marked {α : Type*} (T : List α) (h j : ℕ) : Prop :=
  Fresh T h j ∨ ∃ i, j = i + 1 ∧ Fresh T h i

/-- Every window of `T`, of any length `h` and start `a`, has a leftmost occurrence, which starts at
`a` or before. -/
private theorem exists_first {α : Type*} (T : List α) (h a : ℕ) :
    ∃ s ≤ a, Same T h s a ∧ ∀ s' < s, ¬Same T h s' a := by
  classical
  have ex : ∃ s, Same T h s a := ⟨a, fun _ _ ↦ rfl⟩
  exact ⟨Nat.find ex, Nat.find_min' ex fun _ _ ↦ rfl, Nat.find_spec ex, fun _ ↦ Nat.find_min ex⟩

/-- Let `h > 0`, and let `s` be the start of the leftmost occurrence of the window of length `h`
that starts at `a`. Then the block of length `h` that contains the position `s` forms a fresh
window with the next block. -/
private theorem fresh_of_first {α : Type*} {T : List α} {h a s : ℕ} (hh : 0 < h)
    (same : Same T h s a) (min : ∀ s' < s, ¬Same T h s' a) : Fresh T h (s / h) := by
  intro s' hs' same'
  have h1 := Nat.div_add_mod' s h
  have h2 := Nat.mod_lt s hh
  refine min (s' + s % h) (by omega) fun r hr ↦ ?_
  have h3 := same' (s % h + r) (by omega)
  rw [← add_assoc, ← add_assoc, h1] at h3
  exact h3.trans (same r hr)

/-- Let `h > 0`, let `T` have at most `D * k` distinct substrings of each length `k ≥ 1`, and let
the block `j` of length `h` start inside `T`. Then there are at most `3 * D + 4` blocks `i ≤ j` that
form a fresh window with the next block. -/
private theorem fresh_card_le {α : Type*} {T : List α} {h D j : ℕ} (hh : 0 < h)
    (hD : ∀ k, 1 ≤ k → distinctSubstringCount T k ≤ D * k) (hj : j * h < T.length)
    (F : Finset ℕ) (hF : ∀ i ∈ F, i ≤ j ∧ Fresh T h i) : F.card ≤ 3 * D + 4 := by
  classical
  let G := F.filter fun i ↦ 1 ≤ i ∧ i * h + 3 * h ≤ T.length
  have rest : F ⊆ G ∪ insert 0 (Finset.Icc (j - 2) j) := by
    intro i hi
    have hij := (hF i hi).1
    by_cases hG : 1 ≤ i ∧ i * h + 3 * h ≤ T.length
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hG⟩)
    · refine Finset.mem_union_right _ ?_
      rw [Finset.mem_insert, Finset.mem_Icc]
      by_cases h0 : i = 0
      · exact Or.inl h0
      · refine Or.inr ⟨?_, hij⟩
        by_contra far
        have h1 : (i + 3) * h ≤ j * h := Nat.mul_le_mul_right _ (by omega)
        rw [add_mul] at h1
        exact hG ⟨by omega, by omega⟩
  have card_rest : F.card ≤ G.card + 4 := by
    refine (Finset.card_le_card rest).trans ((Finset.card_union_le _ _).trans ?_)
    have := Finset.card_insert_le 0 (Finset.Icc (j - 2) j)
    simp only [Nat.card_Icc] at this
    omega
  -- The `h` windows of length `3 * h` that start just before a fresh pair are all distinct.
  let win (u : ℕ × ℕ) : List α := (T.drop (u.1 * h - u.2)).take (3 * h)
  have win_get {u v : ℕ × ℕ} (e : win u = win v) {r : ℕ} (hr : r < 3 * h) :
      T[u.1 * h - u.2 + r]? = T[v.1 * h - v.2 + r]? := by
    have := congrArg (·[r]?) e
    simpa [win, List.getElem?_take, hr] using this
  have start {u : ℕ × ℕ} (hu : u ∈ G ×ˢ Finset.range h) :
      Fresh T h u.1 ∧ h ≤ u.1 * h ∧ u.1 * h + 3 * h ≤ T.length ∧ u.2 < h := by
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hu
    obtain ⟨h3, h4, h5⟩ := Finset.mem_filter.mp h1
    exact ⟨(hF _ h3).2, Nat.le_mul_of_pos_left _ h4, h5, Finset.mem_range.mp h2⟩
  have not_before {u v : ℕ × ℕ} (hu : u ∈ G ×ˢ Finset.range h) (hv : v ∈ G ×ˢ Finset.range h)
      (e : win u = win v) : ¬u.1 * h - u.2 < v.1 * h - v.2 := by
    intro lt
    have hu' := start hu
    obtain ⟨fresh, h1, -, h2⟩ := start hv
    refine fresh (u.1 * h - u.2 + v.2) (by omega) fun r hr ↦ ?_
    have := win_get e (r := v.2 + r) (by omega)
    rwa [← add_assoc, ← add_assoc, Nat.sub_add_cancel (by omega)] at this
  have inj : Set.InjOn win ↑(G ×ˢ Finset.range h) := by
    intro u hu v hv e
    have h0 := Nat.le_antisymm (not_lt.mp (not_before hv hu e.symm))
      (not_lt.mp (not_before hu hv e))
    obtain ⟨-, h1, -, h2⟩ := start hu
    obtain ⟨-, h3, -, h4⟩ := start hv
    have eq1 : u.1 = v.1 := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt | lt
      · have := Nat.mul_le_mul_right h (Nat.succ_le_of_lt lt)
        rw [Nat.succ_mul] at this
        omega
      · have := Nat.mul_le_mul_right h (Nat.succ_le_of_lt lt)
        rw [Nat.succ_mul] at this
        omega
    refine Prod.ext eq1 ?_
    rw [eq1] at h0
    omega
  have windows : G.card * h ≤ D * (3 * h) := by
    calc G.card * h = ((G ×ˢ Finset.range h).image win).card := by
          rw [Finset.card_image_of_injOn inj, Finset.card_product, Finset.card_range]
      _ ≤ distinctSubstringCount T (3 * h) := by
          rw [← Set.ncard_coe_finset]
          refine Set.ncard_le_ncard ?_ (T.sublists.finite_toSet.subset fun s hs ↦
            List.mem_sublists.mpr hs.1.sublist)
          intro s hs
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
          obtain ⟨-, h1, h2, h3⟩ := start hu
          refine ⟨(List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix, ?_⟩
          simp only [win, List.length_take, List.length_drop]
          omega
      _ ≤ D * (3 * h) := hD _ (by omega)
  have : G.card ≤ 3 * D := by
    refine Nat.le_of_mul_le_mul_right ?_ hh
    calc G.card * h ≤ D * (3 * h) := windows
      _ = 3 * D * h := by ring
  omega

open Classical in
/-- Let `h > 0`, let `T` have at most `D * k` distinct substrings of each length `k ≥ 1`, and let
`j` be a marked block of length `h` that starts inside `T`. Then fewer than `6 * D + 8` marked
blocks precede it. -/
private theorem marked_count_lt {α : Type*} {T : List α} {h D j : ℕ} (hh : 0 < h)
    (hD : ∀ k, 1 ≤ k → distinctSubstringCount T k ≤ D * k) (hj : j * h < T.length)
    (mark : Marked T h j) : Nat.count (Marked T h) j < 6 * D + 8 := by
  let F := (Finset.range (j + 1)).filter (Fresh T h)
  have cF : F.card ≤ 3 * D + 4 := fresh_card_le hh hD hj F fun i hi ↦
    ⟨by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega, (Finset.mem_filter.mp hi).2⟩
  have sub : (Finset.range (j + 1)).filter (Marked T h) ⊆ F ∪ F.image (· + 1) := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
    rcases h2 with h2 | ⟨i, rfl, h2⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, h2⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨?_, h2⟩))
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp h1; omega)
  have h1 : Nat.count (Marked T h) (j + 1) = Nat.count (Marked T h) j + 1 := by
    rw [Nat.count_succ, ite_eq_left mark]
  have h2 := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have h3 : (F.image (· + 1)).card ≤ F.card := Finset.card_image_le
  rw [← Nat.count_eq_card_filter_range, h1] at h2
  omega

/-! ### The levels of the tree -/

/-- The number of marked blocks before the block of length `h` that contains `y`, times `h`, plus
the offset of `y` in its block. If the block of `y` is marked, this is the position that `y` has
in the concatenation of the marked blocks. -/
private noncomputable def compress (mark : ℕ → Prop) [DecidablePred mark] (h y : ℕ) : ℕ :=
  Nat.count mark (y / h) * h + y % h

/-- Compression never increases a position. -/
private theorem compress_le (mark : ℕ → Prop) [DecidablePred mark] (h y : ℕ) :
    compress mark h y ≤ y := by
  calc compress mark h y ≤ y / h * h + y % h :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.count_le _)) _
    _ = y := Nat.div_add_mod' y h

/-- If the block of length `h` that contains `s` is marked and `r < h`, then the position `s + r` is
compressed to the compression of `s` plus `r`. -/
private theorem compress_add {mark : ℕ → Prop} [DecidablePred mark] {h s r : ℕ}
    (hs : mark (s / h)) (hr : r < h) : compress mark h (s + r) = compress mark h s + r := by
  have h1 := Nat.div_add_mod' s h
  have h2 := Nat.mod_lt s (by omega : 0 < h)
  unfold compress
  by_cases inside : s % h + r < h
  · have e : s + r = s % h + r + s / h * h := by omega
    rw [e, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right,
      Nat.div_eq_of_lt inside, Nat.mod_eq_of_lt inside, zero_add]
    omega
  · have e : s + r = s % h + r - h + (s / h + 1) * h := by rw [add_mul]; omega
    have small : s % h + r - h < h := by omega
    rw [e, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right,
      Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small, zero_add, Nat.count_succ, ite_eq_left hs,
      add_mul]
    omega

/-- For `h > 0`, dividing the compression of `y` for blocks of length `2 * h` by `h` gives twice the
number of marked blocks before the block of `y`, plus the half of its block that contains `y`; the
remainder is the offset of `y` in this half. -/
private theorem compress_two_mul (mark : ℕ → Prop) [DecidablePred mark] {h : ℕ} (hh : 0 < h)
    (y : ℕ) : compress mark (2 * h) y / h = 2 * Nat.count mark (y / (2 * h)) + y / h % 2 ∧
      compress mark (2 * h) y % h = y % h := by
  have e : compress mark (2 * h) y =
      y % h + (2 * Nat.count mark (y / (2 * h)) + y / h % 2) * h := by
    rw [compress, mul_comm 2 h, Nat.mod_mul]
    ring
  rw [e, Nat.add_mul_div_right _ _ hh, Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt (Nat.mod_lt _ hh), Nat.mod_mod, zero_add]
  exact ⟨rfl, rfl⟩

/-- Let the string `T` have length at most `D * 2 ^ K` and at most `D * k` distinct substrings of
each length `k ≥ 1`. Then there are pointer tables `E i` for the levels `i < K` and a table `leaf`
of positions in `T`, such that from every position `p₀` of `T` a query passes through numbers
`x 0 = p₀, …, x K` less than the length of `T`: with `h = 2 ^ (K - i) / 2`, the number `x (i + 1)`
is the entry `x i / h` of `E i` plus `x i % h`, all entries used have an index below
`2 * (6 * D + 8)`, and `T` has the same letter at the position `leaf (x K)` as at `p₀`. -/
private theorem exists_tables {α : Type*} (T : List α) {K D : ℕ} (hn : T.length ≤ D * 2 ^ K)
    (hD : ∀ k, 1 ≤ k → distinctSubstringCount T k ≤ D * k) :
    ∃ (E : ℕ → ℕ → ℕ) (leaf : ℕ → ℕ), ∀ p₀ < T.length, ∃ x : ℕ → ℕ, x 0 = p₀ ∧
      (∀ i ≤ K, x i < T.length) ∧
      (∀ i < K, x i / (2 ^ (K - i) / 2) < 2 * (6 * D + 8) ∧
        E i (x i / (2 ^ (K - i) / 2)) + x i % (2 ^ (K - i) / 2) = x (i + 1)) ∧
      x K < 2 * (6 * D + 8) ∧ T[leaf (x K)]? = T[p₀]? := by
  classical
  choose first first_le first_same first_min using exists_first T
  let mark (i j : ℕ) : Prop := i = 0 ∨ Marked T (2 ^ (K - i)) j
  let half (i : ℕ) : ℕ := 2 ^ (K - (i + 1))
  have half_pos (i) : 0 < half i := Nat.two_pow_pos _
  have half_eq {i} (hi : i < K) : 2 ^ (K - i) = 2 * half i := by
    rw [← pow_succ', show K - (i + 1) + 1 = K - i by omega]
  have mark_lt {i j} (hi : i ≤ K) (hj : j * 2 ^ (K - i) < T.length) (hm : mark i j) :
      Nat.count (mark i) j < 6 * D + 8 := by
    by_cases h0 : i = 0
    · subst h0
      have : j < D := Nat.lt_of_mul_lt_mul_right (hj.trans_le hn)
      exact (Nat.count_le _).trans_lt (by omega)
    · have hm' : Marked T (2 ^ (K - i)) j := hm.resolve_left h0
      have e : mark i = Marked T (2 ^ (K - i)) := funext fun j ↦ by simp [mark, h0]
      convert marked_count_lt (Nat.two_pow_pos _) hD hj hm'
  refine ⟨fun i q ↦ compress (mark (i + 1)) (half i)
      (first (half i) ((2 * Nat.nth (mark i) (q / 2) + q % 2) * half i)),
    fun q ↦ Nat.nth (mark K) q, fun p₀ hp₀ ↦ ?_⟩
  let p (i : ℕ) : ℕ :=
    Nat.rec p₀ (fun i y ↦ first (half i) (y / half i * half i) + y % half i) i
  have p_succ (i) : p (i + 1) = first (half i) (p i / half i * half i) + p i % half i := rfl
  have inv (i) (hi : i ≤ K) :
      p i < T.length ∧ mark i (p i / 2 ^ (K - i)) ∧ T[p i]? = T[p₀]? := by
    induction i with
    | zero => exact ⟨hp₀, Or.inl rfl, rfl⟩
    | succ i ih =>
      obtain ⟨h1, -, h3⟩ := ih (by omega)
      have r_lt := Nat.mod_lt (p i) (half_pos i)
      have dm := Nat.div_add_mod' (p i) (half i)
      have le := first_le (half i) (p i / half i * half i)
      refine ⟨by rw [p_succ]; omega, Or.inr ?_, ?_⟩
      · have fresh := fresh_of_first (half_pos i) (first_same (half i) (p i / half i * half i))
          (first_min (half i) (p i / half i * half i))
        rw [p_succ]
        change Marked T (half i) (_ / half i)
        set s := first (half i) (p i / half i * half i)
        have h4 := Nat.div_add_mod' s (half i)
        have h5 := Nat.mod_lt s (half_pos i)
        by_cases inside : s % half i + p i % half i < half i
        · left
          rwa [show s + p i % half i = s % half i + p i % half i + s / half i * half i by omega,
            Nat.add_mul_div_right _ _ (half_pos i), Nat.div_eq_of_lt inside, zero_add]
        · right
          refine ⟨s / half i, ?_, fresh⟩
          rw [show s + p i % half i = s % half i + p i % half i - half i +
              (s / half i + 1) * half i by rw [add_mul]; omega,
            Nat.add_mul_div_right _ _ (half_pos i), Nat.div_eq_of_lt (by omega), zero_add]
      · rw [p_succ, first_same (half i) (p i / half i * half i) _ r_lt, dm, h3]
  refine ⟨fun i ↦ compress (mark i) (2 ^ (K - i)) (p i), ?_, ?_, ?_, ?_, ?_⟩
  · simp [compress, mark, p, Nat.div_add_mod']
  · exact fun i hi ↦ (compress_le _ _ _).trans_lt (inv i hi).1
  · intro i hi
    obtain ⟨h1, h2, -⟩ := inv i hi.le
    have h3 := mark_lt hi.le ((Nat.div_mul_le_self _ _).trans_lt h1) h2
    obtain ⟨e1, e2⟩ := compress_two_mul (mark i) (half_pos i) (p i)
    have nth := Nat.nth_count h2
    simp only [half_eq hi, Nat.mul_div_cancel_left _ two_pos] at h3 nth ⊢
    rw [e1, e2]
    refine ⟨by omega, ?_⟩
    rw [show (2 * Nat.count (mark i) (p i / (2 * half i)) + p i / half i % 2) / 2 =
        Nat.count (mark i) (p i / (2 * half i)) by omega,
      show (2 * Nat.count (mark i) (p i / (2 * half i)) + p i / half i % 2) % 2 =
        p i / half i % 2 by omega, nth, mul_comm 2 (half i), ← Nat.div_div_eq_div_mul,
      Nat.div_add_mod, p_succ]
    refine (compress_add (Or.inr ?_) (Nat.mod_lt _ (half_pos i))).symm
    exact Or.inl (fresh_of_first (half_pos i) (first_same _ _) (first_min _ _))
  · obtain ⟨h1, h2, -⟩ := inv K le_rfl
    have h3 := mark_lt le_rfl ((Nat.div_mul_le_self _ _).trans_lt h1) h2
    simp only [Nat.sub_self, pow_zero, Nat.div_one, compress, mul_one, Nat.mod_one, add_zero]
      at h3 ⊢
    omega
  · obtain ⟨-, h2, h3⟩ := inv K le_rfl
    simp only [Nat.sub_self, pow_zero, Nat.div_one, compress, mul_one, Nat.mod_one, add_zero]
      at h2 ⊢
    rw [Nat.nth_count h2, h3]

/-! ### The representation -/

/-- Let the letters of `T` be `w`-bit words, and let the length of `T` and `2 ^ K / 2` be less
than `2 ^ w`. Suppose that the tables `E` and `leaf` answer the queries as in `exists_tables`,
with all indices below `W`, and that `S = 1 + K * (W + 1) + W ≤ 2 ^ w`. Then some memory of `S`
cells makes the access program halt after `10 * K + 7` instructions for every position `p₀` of `T`
in register `0` and arbitrary contents of the other registers, with the letter at `p₀` in register
`0` and the memory unchanged. -/
private theorem exists_memory {w K W S : ℕ} (T : List (BitVec w)) (E : ℕ → ℕ → ℕ) (leaf : ℕ → ℕ)
    (hT : T.length < 2 ^ w) (hK : 2 ^ K / 2 < 2 ^ w) (hS : S = 1 + K * (W + 1) + W)
    (hSw : S ≤ 2 ^ w)
    (hE : ∀ p₀ < T.length, ∃ x : ℕ → ℕ, x 0 = p₀ ∧ (∀ i ≤ K, x i < T.length) ∧
      (∀ i < K, x i / (2 ^ (K - i) / 2) < W ∧
        E i (x i / (2 ^ (K - i) / 2)) + x i % (2 ^ (K - i) / 2) = x (i + 1)) ∧
      x K < W ∧ T[leaf (x K)]? = T[p₀]?) :
    ∃ mem : Fin S → BitVec w, ∀ (p₀ : ℕ) (hp₀ : p₀ < T.length) (reg : ℕ → BitVec w),
      reg 0 = BitVec.ofNat w p₀ →
        ∃ s, runExact blockTreeAccess (10 * K + 7) ⟨0, reg, mem⟩ = some s ∧
          s.reg 0 = T[p₀] ∧ s.mem = mem := by
  let cell (c : ℕ) : BitVec w :=
    if c / (W + 1) < K then
      if c % (W + 1) = 0 then BitVec.ofNat w (1 + (c / (W + 1) + 1) * (W + 1))
      else BitVec.ofNat w (E (c / (W + 1)) (c % (W + 1) - 1))
    else T[leaf (c - K * (W + 1))]?.getD 0
  have small {v : ℕ} (hv : v < 2 ^ w) : (BitVec.ofNat w v).toNat = v := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  have div {i q : ℕ} (hq : q < W + 1) :
      (i * (W + 1) + q) / (W + 1) = i ∧ (i * (W + 1) + q) % (W + 1) = q := by
    rw [add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos W), Nat.add_mul_mod_self_right,
      Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq, zero_add]
    exact ⟨rfl, rfl⟩
  have before {i : ℕ} (hi : i < K) : (i + 1) * (W + 1) ≤ K * (W + 1) :=
    Nat.mul_le_mul_right _ hi
  refine ⟨fun a ↦ if a.val = 0 then BitVec.ofNat w (2 ^ K / 2) else cell (a.val - 1),
    fun p₀ hp₀ reg hreg ↦ ?_⟩
  obtain ⟨x, x0, x_lt, x_step, xK, value⟩ := hE p₀ hp₀
  refine access_run (W := W) (x := x) hSw (fun i hi ↦ (x_lt i hi).trans hT) ?_ ?_ ?_ ?_ reg ?_
  · exact ⟨by omega, by simpa using small hK⟩
  · intro i hi
    have h1 := before hi
    rw [add_mul, one_mul] at h1
    refine ⟨by omega, ?_⟩
    obtain ⟨e1, e2⟩ := div (i := i) (Nat.succ_pos W)
    rw [add_zero] at e1 e2
    simp only [show ¬1 + i * (W + 1) = 0 by omega, ite_false, Nat.add_sub_cancel_left, cell, e1, e2,
      hi, ite_true]
    exact small (by rw [add_mul, one_mul]; omega)
  · intro i hi
    have h1 := before hi
    rw [add_mul, one_mul] at h1
    obtain ⟨h2, h3⟩ := x_step i hi
    refine ⟨by omega, ?_⟩
    obtain ⟨e1, e2⟩ := div (i := i) (q := x i / (2 ^ (K - i) / 2) + 1) (by omega)
    have h4 := x_lt (i + 1) hi
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, cell]
    rw [show x i / (2 ^ (K - i) / 2) + (1 + i * (W + 1)) =
      i * (W + 1) + (x i / (2 ^ (K - i) / 2) + 1) by omega, e1, e2, ite_eq_left hi,
      ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, small (by omega), h3]
  · refine ⟨by omega, ?_⟩
    obtain ⟨e1, -⟩ := div (i := K) (Nat.lt_succ_of_lt xK)
    simp only [show ¬1 + K * (W + 1) + x K = 0 by omega, ite_false, cell]
    rw [show 1 + K * (W + 1) + x K - 1 = K * (W + 1) + x K by omega, e1,
      ite_eq_right (lt_irrefl K), Nat.add_sub_cancel_left, value, List.getElem?_eq_getElem hp₀,
      Option.getD_some]
  · rw [hreg, x0]
    exact small (hp₀.trans hT)

/-- **Random access in $O(\delta\log(n/\delta))$ words.** There is an absolute constant $C > 0$
with the following property. Let $w$ be a word width, and let $T$ be a nonempty string whose
letters are $w$-bit words and whose length $n$ satisfies $n < 2^w$, so that a word can hold $n$.
Let $\delta$ be the substring complexity of $T$, the maximum over $k \ge 1$ of the number of
distinct substrings of length $k$ divided by $k$ (`substringComplexity`), and let
$\Lambda = \max\{1, \log_2(n/\delta)\}$. Then there is a memory of $S \le C\,\delta\,\Lambda$
cells of $w$ bits, with $S \le 2^w$ so that a word can address each cell, from which the word-RAM
program `blockTreeAccess` reads every letter of $T$: started with a position $i < n$, counted from
zero, in register $0$ and arbitrary contents of the other registers, the program halts after at
most $C\,\Lambda$ instructions, with the letter of $T$ at position $i$ in register $0$ and the
memory unchanged.

The program is a fixed list of $16$ instructions that does not depend on $T$, $n$ or $w$. The time
to compute the memory from $T$ is not bounded, and nothing is claimed about searching for
patterns.

Source: Tomasz Kociumaka, Gonzalo Navarro, and Nicola Prezza, *Toward a Definitive Compressibility
Measure for Repetitive Sequences*, IEEE Transactions on Information Theory 69(4) (2023), Lemma
IV.6, Theorem IV.8, Corollaries VI.1 and VI.7; LATIN (2020), arXiv:1910.02151
(not read; unverified). The memory layout, the program and the constant used in the proof are
derived here. -/
theorem exists_blockTree_access :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℕ) (T : List (BitVec w)), T ≠ [] → T.length < 2 ^ w →
      ∃ (S : ℕ) (mem : Fin S → BitVec w), S ≤ 2 ^ w ∧
        S ≤ C * ((substringComplexity T).val *
          max 1 (Real.logb 2 (T.length / (substringComplexity T).val))) ∧
        ∀ (i : ℕ) (hi : i < T.length) (reg : ℕ → BitVec w), reg 0 = BitVec.ofNat w i →
          ∃ (t : ℕ) (s : State w S),
            t ≤ C * max 1 (Real.logb 2 (T.length / (substringComplexity T).val)) ∧
            runExact blockTreeAccess t ⟨0, reg, mem⟩ = some s ∧ s.reg 0 = T[i] ∧ s.mem = mem := by
  refine ⟨171, by norm_num, fun w T ne hT ↦ ?_⟩
  have ratio {k : ℕ} (hk : 1 ≤ k) :
      (distinctSubstringCount T k : ℚ) / k ≤ (substringComplexity T).val :=
    (substringComplexity T).property.2 ⟨k, hk, rfl⟩
  have one_le : 1 ≤ (substringComplexity T).val := by
    refine le_trans ?_ (ratio le_rfl)
    rw [Nat.cast_one, div_one, Nat.one_le_cast, distinctSubstringCount]
    have fin : {s : List (BitVec w) | s.IsInfix T ∧ s.length = 1}.Finite :=
      T.sublists.finite_toSet.subset fun s hs ↦ List.mem_sublists.mpr hs.1.sublist
    exact (Set.ncard_pos fin).mpr ⟨[T.head ne], ⟨[], T.tail, by simp⟩, rfl⟩
  generalize (substringComplexity T).val = δ at ratio one_le ⊢
  let D := ⌈δ⌉₊
  have hδD : δ ≤ D := Nat.le_ceil δ
  have hDδ : (D : ℚ) < δ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hD (k : ℕ) (hk : 1 ≤ k) : distinctSubstringCount T k ≤ D * k := by
    have h := (div_le_iff₀ (by exact_mod_cast hk)).mp ((ratio hk).trans hδD)
    exact_mod_cast h
  have hD1 : 1 ≤ D := by exact_mod_cast one_le.trans hδD
  have ex : ∃ K, T.length ≤ D * 2 ^ K :=
    ⟨T.length, Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ hD1)⟩
  let K := Nat.find ex
  have hK : T.length ≤ D * 2 ^ K := Nat.find_spec ex
  have hK' : K = 0 ∨ ∃ k, K = k + 1 ∧ D * 2 ^ k < T.length := by
    rcases Nat.eq_zero_or_eq_succ_pred K with h | h
    · exact Or.inl h
    · exact Or.inr ⟨K - 1, h, not_le.mp (Nat.find_min ex (by omega : K - 1 < K))⟩
  have δ_one : (1 : ℝ) ≤ δ := by exact_mod_cast one_le
  have δ_pos : (0 : ℝ) < δ := one_pos.trans_le δ_one
  have n_pos : (0 : ℝ) < T.length := by exact_mod_cast List.length_pos_iff.mpr ne
  let Λ : ℝ := max 1 (Real.logb 2 (T.length / δ))
  have hΛ : 1 ≤ Λ := le_max_left _ _
  have K_le : (K : ℝ) ≤ Λ + 1 := by
    rcases hK' with h | ⟨k, h, hk⟩
    · rw [h, Nat.cast_zero]
      linarith
    · have : (k : ℝ) ≤ Real.logb 2 (T.length / δ) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (div_pos n_pos δ_pos), le_div_iff₀ δ_pos,
          Real.rpow_natCast]
        have h1 : (D * 2 ^ k : ℝ) ≤ T.length := by exact_mod_cast hk.le
        have h2 : (δ : ℝ) ≤ D := by exact_mod_cast hδD
        have h3 : (0 : ℝ) < 2 ^ k := by positivity
        nlinarith
      rw [h, Nat.cast_add_one]
      linarith [le_max_right 1 (Real.logb 2 (T.length / δ))]
  let W := 2 * (6 * D + 8)
  have size : ((1 + K * (W + 1) + W : ℕ) : ℝ) ≤ 171 * (δ * Λ) := by
    have h1 : (D : ℝ) < δ + 1 := by exact_mod_cast hDδ
    have h2 : (W : ℝ) + 1 ≤ 57 * δ := by
      simp only [W]
      push_cast
      linarith
    push_cast
    calc 1 + K * ((W : ℝ) + 1) + W = (K + 1) * (W + 1) := by ring
      _ ≤ (3 * Λ) * (57 * δ) := by
          gcongr
          linarith
      _ = 171 * (δ * Λ) := by ring
  by_cases small : 1 + K * (W + 1) + W ≤ T.length + 1
  · obtain ⟨E, leaf, hE⟩ := exists_tables T hK hD
    have hK2 : 2 ^ K / 2 < 2 ^ w := by
      rcases hK' with h | ⟨k, h, hk⟩
      · rw [h]
        exact Nat.two_pow_pos w
      · rw [h, pow_succ, Nat.mul_div_cancel _ two_pos]
        exact ((Nat.le_mul_of_pos_left _ hD1).trans_lt hk).trans hT
    obtain ⟨mem, hmem⟩ := exists_memory (W := W) T E leaf hT hK2 rfl (by omega) hE
    refine ⟨_, mem, by omega, size, fun i hi reg hreg ↦ ?_⟩
    obtain ⟨s, hs⟩ := hmem i hi reg hreg
    refine ⟨_, s, ?_, hs⟩
    push_cast
    linarith
  · -- The text itself is a tree without levels.
    obtain ⟨mem, hmem⟩ := exists_memory (K := 0) (W := T.length) T (fun _ q ↦ q) id hT
      (Nat.two_pow_pos w) rfl (by omega) fun p₀ hp₀ ↦
        ⟨fun _ ↦ p₀, rfl, fun _ _ ↦ hp₀, by simp, hp₀, rfl⟩
    refine ⟨_, mem, by omega, le_trans ?_ size, fun i hi reg hreg ↦ ?_⟩
    · exact_mod_cast (by omega : 1 + 0 * (T.length + 1) + T.length ≤ 1 + K * (W + 1) + W)
    · obtain ⟨s, hs⟩ := hmem i hi reg hreg
      refine ⟨_, s, ?_, hs⟩
      push_cast
      linarith

end Cslib.CombinatoricsOnWords
