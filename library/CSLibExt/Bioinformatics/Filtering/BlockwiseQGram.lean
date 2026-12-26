/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Filtering.QGramLemma
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.Rotate
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Blockwise q-gram comparison of rotations

For an alphabet `Fin s`, `finFunctionFinEquiv` encodes the actual `q`-grams as exact
integer keys. Windows count overlapping occurrences, including repetitions. The objective compares
corresponding blocks; it does not count grams that straddle a block boundary.

A rotating block of width `u` has `u + 1 - q` gram starts (truncated at zero). If it has at least
one start, sliding one letter brings in the gram at the old block start **plus the number of
starts**, not plus `u` as printed in Step 3. With no starts there is no incoming gram. The signed
count is target minus window. Removing then adding updates the running sum of absolute values
at one coordinate at a time, even for identical keys.
The paper assumes positive `q`; at `q = 0` we follow `qGram` and count `u + 1` empty grams.

Reference: Grossi et al., *Circular sequence comparison: algorithms and applications*,
Algorithms for Molecular Biology 11:12 (2016), Definition 1 and the sliding-window argument
in the proof of Theorem 1, <https://doi.org/10.1186/s13015-016-0076-6>.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Filtering.BlockwiseQGram

open QGramLemma

variable {s m n p β u v q : ℕ}

/-- Integer keys of the successive overlapping windows. The alphabet size need not be prime. -/
def keys (q : ℕ) (x : Fin m → Fin s) : List (Fin (s ^ q)) :=
  List.ofFn fun i => finFunctionFinEquiv (qGram x q i)

/-- The multiplicity of an actual gram, including repeated occurrences at different offsets. -/
def profile (x : Fin m → Fin s) (g : Fin q → Fin s) : ℕ :=
  (List.ofFn (qGram x q)).count g

/-- Encoding neither identifies distinct grams nor changes their multiplicities. -/
theorem count_keys (x : Fin m → Fin s) (g : Fin q → Fin s) :
    (keys q x).count (finFunctionFinEquiv g) = profile x g := by
  unfold keys profile
  change ((List.ofFn (finFunctionFinEquiv ∘ qGram x q)).count _) = _
  rw [← List.map_ofFn]
  exact List.count_map_of_injective _ _ finFunctionFinEquiv.injective _

/-- Distance from the first occurrence vector to the second, computed over the finite key space. -/
def distance (q : ℕ) (x : Fin m → Fin s) (y : Fin n → Fin s) : ℤ :=
  ∑ k, |((keys q y).count k : ℤ) - (keys q x).count k|

/-- The computed distance is the L1 sum over actual grams, without rank assumptions. -/
theorem distance_eq_sum (x : Fin m → Fin s) (y : Fin n → Fin s) :
    distance q x y = ∑ g : Fin q → Fin s, |(profile x g : ℤ) - profile y g| := by
  unfold distance
  rw [← finFunctionFinEquiv.sum_comp]
  simp only [count_keys, abs_sub_comm (a := (profile y _ : ℤ))]

/-- In particular, equal words have zero distance. -/
@[simp] theorem distance_self (x : Fin m → Fin s) : distance q x x = 0 := by
  simp [distance]

/-- The score is nonnegative even when one or both words have no windows. -/
theorem distance_nonneg (x : Fin m → Fin s) (y : Fin n → Fin s) : 0 ≤ distance q x y :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Swapping the words does not change their score. -/
theorem distance_comm (x : Fin m → Fin s) (y : Fin n → Fin s) :
    distance q x y = distance q y x := by simp only [distance, abs_sub_comm]

/-- The triangle law compares words without assuming their lengths agree. -/
theorem distance_triangle (x : Fin m → Fin s) (y : Fin n → Fin s) (z : Fin p → Fin s) :
    distance q x z ≤ distance q x y + distance q y z := by
  unfold distance
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => (abs_sub_le _ ((keys q y).count k : ℤ) _).trans_eq
    (add_comm _ _)

/-- The `j`th consecutive block; the product length enforces exact divisibility. -/
def block (x : Fin (β * u) → Fin s) (j : Fin β) : Fin u → Fin s :=
  fun i => x (finProdFinEquiv (j, i))

/-- Sum of corresponding block distances (Definition 1). The two block widths may differ. -/
def blockDistance (q : ℕ) (x : Fin (β * u) → Fin s) (y : Fin (β * v) → Fin s) : ℤ :=
  ∑ j : Fin β, distance q (block x j) (block y j)

/-- Expanding the block objective gives the sum of the absolute differences of the actual
occurrence counts in corresponding blocks, not a comparison of aligned gram positions. -/
theorem blockDistance_eq_sum (x : Fin (β * u) → Fin s) (y : Fin (β * v) → Fin s) :
    blockDistance q x y = ∑ j : Fin β, ∑ g : Fin q → Fin s,
      |(profile (block x j) g : ℤ) - profile (block y j) g| := by
  simp only [blockDistance, distance_eq_sum]

/-- The triangle inequality also holds after partitioning each word into `β` blocks. -/
theorem blockDistance_triangle (x : Fin (β * u) → Fin s) (y : Fin (β * v) → Fin s)
    (z : Fin (β * p) → Fin s) :
    blockDistance q x z ≤ blockDistance q x y + blockDistance q y z := by
  unfold blockDistance
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => distance_triangle (block x j) (block y j) (block z j)

/-- For a single block there is no boundary at which to lose an occurrence. -/
theorem blockDistance_one (x : Fin m → Fin s) (y : Fin n → Fin s) :
    blockDistance (β := 1) q (fun i => x (i.cast (Nat.one_mul m)))
      (fun i => y (i.cast (Nat.one_mul n))) = distance q x y := by
  simp only [blockDistance, Fin.sum_univ_one]
  rfl

/-- Left rotation by an arbitrary natural offset; the position of each letter is reduced modulo
`m`. For `i < m` this reads the suffix at `i` followed by the length-`i` prefix. -/
def rotate (x : Fin m → Fin s) (i : ℕ) : Fin m → Fin s :=
  fun k => x ⟨(i + k) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

/-- The modular coordinates give Mathlib's left list rotation, for all cyclic indices. -/
theorem ofFn_rotate (x : Fin m → Fin s) (i : ℕ) :
    List.ofFn (rotate x i) = (List.ofFn x).rotate i := by
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    simp [List.getElem_rotate, rotate, Nat.add_comm]

/-- Each valid length-`m` window of the doubled word is the corresponding rotation. -/
theorem rotate_eq_window (x : Fin m → Fin s) {i : ℕ} (hi : i < m) :
    List.ofFn (rotate x i) = (((List.ofFn x ++ List.ofFn x).drop i).take m) := by
  have h : i ≤ (List.ofFn x).length := by simpa using hi.le
  rw [ofFn_rotate, List.rotate_eq_drop_append_take h, List.drop_append_of_le_length h,
    List.take_append]
  simp [List.take_of_length_le, Nat.sub_sub_self hi.le]

private def keyTable (q : ℕ) (x : Fin m → Fin s) : Vector (Fin (s ^ q)) m :=
  Vector.ofFn fun i : Fin m => finFunctionFinEquiv fun t : Fin q =>
    x ⟨(i.val + t.val) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private def periodic {K : Type*} (hm : 0 < m) (a : Vector K m) (i : ℕ) : K :=
  a[i % m]'(Nat.mod_lt _ hm)

private def segment {K : Type*} (f : ℕ → K) (i n : ℕ) : List K :=
  List.ofFn fun t : Fin n => f (i + t.val)

private theorem keys_block_rotate (hm : 0 < β * u) (x : Fin (β * u) → Fin s) (i : ℕ)
    (j : Fin β) : keys q (block (rotate x i) j) =
      segment (periodic hm (keyTable q x)) (i + j.val * u) (u + 1 - q) := by
  unfold keys segment
  congr 1
  funext k
  unfold periodic keyTable
  rw [Vector.getElem_ofFn]
  congr 1
  funext t
  unfold qGram block rotate
  congr 1
  apply Fin.ext
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Nat.mod_add_mod]
  congr 1
  ac_rfl

private theorem segment_shift {K : Type*} [DecidableEq K] (f : ℕ → K) (i n : ℕ) (k : K) :
    ((segment f (i + 1) (n + 1)).count k : ℤ) = (segment f i (n + 1)).count k -
      (if f i = k then 1 else 0) + (if f (i + (n + 1)) = k then 1 else 0) := by
  have h₁ : segment f i (n + 1) = f i :: segment f (i + 1) n := by
    unfold segment
    rw [List.ofFn_succ]
    simp [Nat.add_assoc, Nat.add_comm 1]
  have h₂ : segment f (i + 1) (n + 1) = segment f (i + 1) n ++ [f (i + (n + 1))] := by
    unfold segment
    rw [List.ofFn_succ']
    simp [List.concat_eq_append, Nat.add_assoc, Nat.add_comm 1]
  rw [h₁, h₂, List.count_cons, List.count_append]
  split_ifs <;> simp_all

private structure Row (N : ℕ) where
  counts : Vector ℤ N
  score : ℤ
  writes : ℕ

private def initial {N : ℕ} (xs ys : List (Fin N)) : Row N :=
  let d := fun k => (ys.count k : ℤ) - xs.count k
  ⟨Vector.ofFn d, ∑ k, |d k|, 0⟩

private def bump {N : ℕ} (r : Row N) (k : Fin N) (d : ℤ) : Row N :=
  let a := r.counts[k.val]
  ⟨r.counts.set k.val (a + d), r.score + (|a + d| - |a|), r.writes + 1⟩

private def Consistent {N : ℕ} (r : Row N) : Prop :=
  r.score = ∑ t : Fin N, |r.counts[t.val]|

private theorem bump_counts {N : ℕ} (r : Row N) (k t : Fin N) (d : ℤ) :
    (bump r k d).counts[t.val] = r.counts[t.val] + (if k = t then d else 0) := by
  simp only [bump, Vector.getElem_set, Fin.val_inj]
  split_ifs with h
  · subst t; rfl
  · simp

private theorem bump_consistent {N : ℕ} (r : Row N) (k : Fin N) (d : ℤ) (h : Consistent r) :
    Consistent (bump r k d) := by
  let changeAt := |r.counts[k.val] + d| - |r.counts[k.val]|
  have per (t : Fin N) : |(bump r k d).counts[t.val]| =
      |r.counts[t.val]| + (if k = t then changeAt else 0) := by
    rw [bump_counts]
    split_ifs with ht
    · subst t; dsimp [changeAt]; omega
    · simp
  unfold Consistent
  simp only [per, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact congrArg (· + changeAt) h

private def shift {N : ℕ} (f : ℕ → Fin N) (start length : ℕ) (r : Row N) : Row N :=
  if length = 0 then r else bump (bump r (f start) 1) (f (start + length)) (-1)

private def Represents {N : ℕ} (r : Row N) (xs ys : List (Fin N)) : Prop :=
  Consistent r ∧ ∀ t : Fin N, r.counts[t.val] = (ys.count t : ℤ) - xs.count t

private theorem initial_represents {N : ℕ} (xs ys : List (Fin N)) :
    Represents (initial xs ys) xs ys := by simp [Represents, Consistent, initial]

private theorem shift_represents {N : ℕ} {r : Row N} (f : ℕ → Fin N) (start length : ℕ)
    (ys : List (Fin N)) (h : Represents r (segment f start length) ys) :
    Represents (shift f start length r) (segment f (start + 1) length) ys := by
  cases length with
  | zero => simpa [shift, segment] using h
  | succ n =>
    simp only [shift, Nat.succ_ne_zero, ↓reduceIte]
    refine ⟨bump_consistent _ _ _ (bump_consistent _ _ _ h.1), fun t => ?_⟩
    rw [bump_counts, bump_counts, h.2, segment_shift]
    split_ifs <;> omega

private def startRows (q : ℕ) (x : Fin (β * u) → Fin s) (y : Fin (β * v) → Fin s) :
    Vector (Row (s ^ q)) β :=
  Vector.ofFn fun j => initial (keys q (block (rotate x 0) j)) (keys q (block y j))

private def advance {N : ℕ} (f : ℕ → Fin N) (u len i : ℕ) (rs : Vector (Row N) β) :
    Vector (Row N) β := Vector.ofFn fun j => shift f (i + j.val * u) len rs[j.val]

private def total {N : ℕ} (rs : Vector (Row N) β) : ℤ := ∑ j : Fin β, rs[j.val].score

private def Aligned (q : ℕ) (x : Fin (β * u) → Fin s) (y : Fin (β * v) → Fin s)
    (i : ℕ) (rs : Vector (Row (s ^ q)) β) : Prop := ∀ j : Fin β,
  Represents rs[j.val] (keys q (block (rotate x i) j)) (keys q (block y j))

private theorem start_aligned (x : Fin (β * u) → Fin s) (y : Fin (β * v) → Fin s) :
    Aligned q x y 0 (startRows q x y) := by
  intro j
  simpa only [startRows, Vector.getElem_ofFn] using
    initial_represents (keys q (block (rotate x 0) j)) (keys q (block y j))

private theorem advance_aligned (hm : 0 < β * u) {x : Fin (β * u) → Fin s}
    {y : Fin (β * v) → Fin s} {i : ℕ} {rs : Vector (Row (s ^ q)) β}
    (h : Aligned q x y i rs) : Aligned q x y (i + 1)
      (advance (periodic hm (keyTable q x)) u (u + 1 - q) i rs) := by
  intro j
  have hj := h j
  rw [keys_block_rotate hm] at hj ⊢
  simp only [advance, Vector.getElem_ofFn]
  rw [show i + 1 + j.val * u = (i + j.val * u) + 1 by omega]
  exact shift_represents _ _ _ _ hj

private theorem total_eq {x : Fin (β * u) → Fin s} {y : Fin (β * v) → Fin s} {i : ℕ}
    {rs : Vector (Row (s ^ q)) β} (h : Aligned q x y i rs) :
    total rs = blockDistance q (rotate x i) y := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h j).1]
  exact Finset.sum_congr rfl fun t _ => congrArg abs ((h j).2 t)

/-- The least optimal rotation, its score, and the number of single-key updates after setup. -/
structure SearchResult where
  /-- Zero-based left rotation. -/
  index : ℕ
  /-- Blockwise q-gram distance at `index`. -/
  score : ℤ
  /-- Number of executed `bump` operations (not preprocessing or machine time). -/
  updates : ℕ
  deriving DecidableEq, Repr

private def scan {N : ℕ} (f : ℕ → Fin N) (u len : ℕ) (initialRows : Vector (Row N) β) :
    ℕ → Vector (Row N) β × ℕ × ℤ
  | 0 => (initialRows, 0, total initialRows)
  | i + 1 =>
    let prev := scan f u len initialRows i
    let next := advance f u len i prev.1
    let d := total next
    if d < prev.2.2 then (next, i + 1, d) else (next, prev.2.1, prev.2.2)

/-- Scan every left rotation, using a periodic table of exact gram keys. `none` means the
rotating word is empty. A rotating block shorter than `q` issues no updates, regardless of the
target block width. Ties retain the earlier position. The dense tables and initialization do not
implement the paper's linear-time suffix array. -/
@[no_expose] def minimizingRotation (q : ℕ) (x : Fin (β * u) → Fin s) (y : Fin (β * v) → Fin s) :
    Option SearchResult :=
  if hm : 0 < β * u then
    let (rows, best, score) := scan (periodic hm (keyTable q x)) u (u + 1 - q)
      (startRows q x y) (β * u - 1)
    some ⟨best, score, ∑ j : Fin β, rows[j.val].writes⟩
  else none

private def Best (F : ℕ → ℤ) (i k : ℕ) (d : ℤ) : Prop :=
  k ≤ i ∧ d = F k ∧ (∀ t ≤ i, d ≤ F t) ∧ ∀ t < k, d < F t

private theorem best_next {F : ℕ → ℤ} {i k : ℕ} {d : ℤ} (h : Best F i k d) :
    if F (i + 1) < d then Best F (i + 1) (i + 1) (F (i + 1)) else Best F (i + 1) k d := by
  obtain ⟨hk, hd, hmin, hfirst⟩ := h
  split_ifs with h
  · refine ⟨le_rfl, rfl, fun t ht => ?_, fun t ht => h.trans_le (hmin t (by omega))⟩
    rcases Nat.lt_or_eq_of_le ht with ht | rfl
    · exact (h.trans_le (hmin t (by omega))).le
    · rfl
  · refine ⟨by omega, hd, fun t ht => ?_, hfirst⟩
    rcases Nat.lt_or_eq_of_le ht with ht | rfl
    · exact hmin t (by omega)
    · exact le_of_not_gt h

private theorem scan_invariant (hm : 0 < β * u) (x : Fin (β * u) → Fin s)
    (y : Fin (β * v) → Fin s) (q i : ℕ) :
    let result := scan (periodic hm (keyTable q x)) u (u + 1 - q) (startRows q x y) i
    Aligned q x y i result.1 ∧
      Best (fun k => blockDistance q (rotate x k) y) i result.2.1 result.2.2 ∧
      ∀ j : Fin β, result.1[j.val].writes = i * (if u + 1 - q = 0 then 0 else 2) := by
  induction i with
  | zero =>
    have h := start_aligned (q := q) x y
    refine ⟨h, ⟨le_rfl, total_eq h, ?_, by simp [scan]⟩, ?_⟩
    · intro t ht
      obtain rfl := Nat.eq_zero_of_le_zero ht
      exact (total_eq h).le
    · simp [scan, startRows, initial]
  | succ i ih =>
    dsimp only at ih ⊢
    obtain ⟨ha, hb, hw⟩ := ih
    have hn := advance_aligned hm ha
    have hb' := best_next hb
    rw [← total_eq hn] at hb'
    have op (j : Fin β) : (advance (periodic hm (keyTable q x)) u (u + 1 - q) i
        (scan (periodic hm (keyTable q x)) u (u + 1 - q) (startRows q x y) i).1)[j.val].writes =
          (i + 1) * (if u + 1 - q = 0 then 0 else 2) := by
      simp only [advance, Vector.getElem_ofFn, shift]
      split_ifs with h
      · simpa [h] using hw j
      · simp only [bump, hw, ite_eq_right h, Nat.add_mul, one_mul]
    rw [scan]
    dsimp only
    split <;> rename_i h
    · exact ⟨hn, by simpa [h] using hb', op⟩
    · exact ⟨hn, by simpa [h] using hb', op⟩

/-- Precisely an empty rotating word has no admissible index. -/
theorem minimizingRotation_eq_none_iff (x : Fin (β * u) → Fin s) (y : Fin (β * v) → Fin s) :
    minimizingRotation q x y = none ↔ β * u = 0 := by
  unfold minimizingRotation
  split <;> rename_i h
  · simp [Nat.ne_of_gt h]
  · simp [Nat.eq_zero_of_not_pos h]

/-- The incremental scan attains the minimum over all admissible rotations; among ties it
returns the least index. Each one-letter shift performs two single-key updates per rotating block
if `q ≤ u`, where `u` is the rotating block width, and none otherwise. For a nonempty rotating word
of length `m = β * u`, this gives `2 * β * (m - 1)` updates when `q ≤ u`, including `q = 0`.
This counts updates, not allocation, rank preprocessing, or machine time. -/
theorem minimizingRotation_correct (x : Fin (β * u) → Fin s) (y : Fin (β * v) → Fin s)
    (hm : 0 < β * u) : ∃ r, minimizingRotation q x y = some r ∧ r.index < β * u ∧
      r.score = blockDistance q (rotate x r.index) y ∧
      (∀ i < β * u, r.score ≤ blockDistance q (rotate x i) y) ∧
      (∀ i < r.index, r.score < blockDistance q (rotate x i) y) ∧
      r.updates = β * ((β * u - 1) * (if q ≤ u then 2 else 0)) := by
  have H := scan_invariant hm x y q (β * u - 1)
  unfold minimizingRotation
  rw [dite_eq_left hm]
  generalize scan (periodic hm (keyTable q x)) u (u + 1 - q) (startRows q x y)
    (β * u - 1) = st at H ⊢
  rcases st with ⟨rs, k, d⟩
  obtain ⟨_, ⟨hk, hd, hmin, hfirst⟩, hw⟩ := H
  refine ⟨_, rfl, by dsimp at hk ⊢; omega, hd, fun i hi => hmin i (by omega), hfirst, ?_⟩
  dsimp only at hw ⊢
  simp only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  split_ifs <;> omega

end Cslib.Bioinformatics.Filtering.BlockwiseQGram
