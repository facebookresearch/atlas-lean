/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GijswijtSequence
import MathlibExt.Computability.TuringMachine.Program
import Mathlib.Data.List.Infix
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Nat.ModEq

/-!
# Repeated lists and prefixes of Gijswijt sequences

Basic facts shared by the proofs about Gijswijt's sequence: the list `copies n W` made of `n`
copies of a list `W`, its entries, prefixes and suffixes, and its relation to the curling
number, together with the prefixes `gijswijtPrefix q n` of the `q`th order Gijswijt sequence.
-/

namespace MetaMathlibExt.Gijswijt

@[expose] public section

/-- `copies n W` is the list `W ++ W ++ ⋯ ++ W` made of `n` copies of `W`. It is, by
definition, the list `TM2Program.rep W n` of repeated blocks, so the lemmas below about zero,
`n + 1` and `a + b` copies are those of `TM2Program.rep` for lists of natural numbers. -/
def copies (n : ℕ) (W : List ℕ) : List ℕ :=
  (List.replicate n W).flatten

/-- Zero copies of a list form the empty list. This is `TM2Program.rep_zero`. -/
theorem copies_zero (W : List ℕ) : copies 0 W = [] := TM2Program.rep_zero W

/-- `n + 1` copies of `W` are `W` followed by `n` copies of `W`. This is
`TM2Program.rep_succ`. -/
theorem copies_succ (n : ℕ) (W : List ℕ) :
    copies (n + 1) W = W ++ copies n W := TM2Program.rep_succ W n

/-- `a + b` copies of `W` are `a` copies of `W` followed by `b` copies of `W`. This is
`TM2Program.rep_add`. -/
theorem copies_add (a b : ℕ) (W : List ℕ) :
    copies (a + b) W = copies a W ++ copies b W := TM2Program.rep_add W a b

/-- `n` copies of `W` have length `n * W.length`. -/
theorem copies_length (n : ℕ) (W : List ℕ) :
    (copies n W).length = n * W.length := by
  induction n with
  | zero => simp [copies_zero]
  | succ n ih => rw [copies_succ, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

/-- For `i < n * W.length`, the entry of `copies n W` at index `i` is the entry of
`W` at index `i % W.length`. -/
theorem copies_get {n i : ℕ} {W : List ℕ} (hi : i < n * W.length) :
    (copies n W)[i]? = W[i % W.length]? := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [copies_succ]
    by_cases h : i < W.length
    · rw [List.getElem?_append_left h, Nat.mod_eq_of_lt h]
    · have hsplit : i = W.length + (i - W.length) := by omega
      rw [List.getElem?_append_right (by omega), ih, ← Nat.add_mod_left, ← hsplit]
      rw [Nat.succ_mul] at hi
      omega

/-- `W` is a suffix of `n + 1` copies of `W`, with `n` copies of `W` before it, by
`TM2Program.rep_succ'`. -/
theorem copies_tail (W : List ℕ) (n : ℕ) : W <:+ copies (n + 1) W :=
  ⟨copies n W, (TM2Program.rep_succ' W n).symm⟩

/-- The list `gijswijtPrefix q n` of the first `n` terms of the `q`th order Gijswijt
sequence has length `n`. -/
theorem prefix_length (q n : ℕ) : (gijswijtPrefix q n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gijswijtPrefix, ih]

/-- For `n ≤ l`, the first `n` terms of the `q`th order Gijswijt sequence form a prefix of
its first `l` terms. -/
theorem prefix_mono (q : ℕ) {n l : ℕ} (h : n ≤ l) :
    gijswijtPrefix q n <+: gijswijtPrefix q l := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | step _ ih => exact ih.trans (List.prefix_append _ _)

/-- For `n ≤ l`, the first `n` elements of `gijswijtPrefix q l` are `gijswijtPrefix q n`. -/
theorem prefix_take (q : ℕ) {n l : ℕ} (h : n ≤ l) :
    (gijswijtPrefix q l).take n = gijswijtPrefix q n := by
  simpa only [prefix_length] using (List.prefix_iff_eq_take.mp (prefix_mono q h)).symm

/-- A prefix `W` of `gijswijtPrefix q n` is `gijswijtPrefix q W.length`. -/
theorem eq_prefix {q n : ℕ} {W : List ℕ} (h : W <+: gijswijtPrefix q n) :
    W = gijswijtPrefix q W.length := by
  have hlen := h.length_le
  rw [prefix_length] at hlen
  rw [List.prefix_iff_eq_take.mp h, prefix_take q hlen, prefix_length]

/-- A prefix `U` of `W` has the same entries as `W` at the indices below `U.length`. This is
the forward direction of `List.prefix_iff_getElem?`, with `U[i]?` written as `some U[i]`. -/
theorem get_of_prefix {U W : List ℕ} (h : U <+: W) {i : ℕ} (hi : i < U.length) :
    U[i]? = W[i]? := by
  rw [List.getElem?_eq_getElem hi]
  exact (List.prefix_iff_getElem?.mp h i hi).symm

/-- For `i < n`, the entry of `gijswijtPrefix q n` at index `i` is
`max q (curlingNumber (gijswijtPrefix q i))`. -/
theorem prefix_get (q : ℕ) {n i : ℕ} (hi : i < n) :
    (gijswijtPrefix q n)[i]? = some (max q (curlingNumber (gijswijtPrefix q i))) := by
  rw [← get_of_prefix (prefix_mono q (n := i + 1) (by omega)) (by simp [prefix_length])]
  simp [gijswijtPrefix, prefix_length]

/-- The term `gijswijtTerm q (n + 1)` equals `q` if and only if the curling number of
`gijswijtPrefix q n` is at most `q`. -/
theorem next_eq_order {q n : ℕ} :
    gijswijtTerm q (n + 1) = q ↔ curlingNumber (gijswijtPrefix q n) ≤ q := by
  simp [gijswijtTerm, gijswijtPrefix]

/-- Every element of `copies n W` is an element of `W`. -/
theorem mem_of_mem_copies {n q : ℕ} {W : List ℕ} (h : q ∈ copies n W) : q ∈ W := by
  obtain ⟨V, hV, hq⟩ := List.mem_flatten.mp h
  exact (List.eq_of_mem_replicate hV) ▸ hq

/-- If `n` copies of a nonempty list `Y`, with `0 < n`, form a suffix of `W`, then
`n ≤ curlingNumber W`. -/
theorem le_curling_of_suffix {n : ℕ} {W Y : List ℕ} (hn : 0 < n) (hY : Y ≠ [])
    (h : copies n Y <:+ W) : n ≤ curlingNumber W := by
  have hlen := h.length_le
  rw [copies_length] at hlen
  have hy : 0 < Y.length := List.length_pos_iff.mpr hY
  have hle : Y.length ≤ n * Y.length := by
    simpa using Nat.mul_le_mul_right Y.length (show 1 ≤ n by omega)
  have hnk : n ≤ n * Y.length := by
    simpa using Nat.mul_le_mul_left n (show 1 ≤ Y.length by omega)
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hlast : Y <:+ W := (copies_tail Y p).trans h
  unfold curlingNumber
  refine le_trans (Finset.le_sup (f := id) ?_) le_sup_left
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, Y.length, by omega, hy, hlen, ?_⟩
  rw [← List.suffix_iff_eq_drop.mp hlast, ← copies, ← copies_length]
  exact (List.suffix_iff_eq_drop.mp h).symm

/-- If `1 ≤ b < curlingNumber W`, then `n` copies of some nonempty list `Y`, with
`b < n`, form a suffix of `W`. -/
theorem exists_copies_suffix {W : List ℕ} {b : ℕ} (hb : 1 ≤ b)
    (h : b < curlingNumber W) :
    ∃ n Y, b < n ∧ Y ≠ [] ∧ copies n Y <:+ W := by
  unfold curlingNumber at h
  have hsup := lt_of_not_ge (fun hle => h.not_ge (sup_le hle hb))
  obtain ⟨n, hn, hbn⟩ : ∃ n ∈ _, b < id n := by
    by_contra! hbound
    exact hsup.not_ge (Finset.sup_le hbound)
  change b < n at hbn
  simp only [Finset.mem_filter, Finset.mem_range] at hn
  obtain ⟨_, d, _, hd, hnd, hdrop⟩ := hn
  refine ⟨n, W.drop (W.length - d), hbn, ?_, ?_⟩
  · have hdn : d ≤ n * d := by
      simpa using Nat.mul_le_mul_right d (show 1 ≤ n by omega)
    rw [← List.length_pos_iff, List.length_drop]
    omega
  · rw [copies, ← hdrop]
    exact List.drop_suffix _ _

/-- `n` copies of `U ++ V` followed by `U` are `U` followed by `n` copies of `V ++ U`. -/
theorem copies_rotate (n : ℕ) (U V : List ℕ) :
    copies n (U ++ V) ++ U = U ++ copies n (V ++ U) := by
  induction n with
  | zero => simp [copies_zero]
  | succ n ih =>
    rw [copies_succ, copies_succ, List.append_assoc, ih]
    simp only [List.append_assoc]

/-- If `W` is a prefix of `gijswijtPrefix q n` and `k` copies of a list `Y` that contains `q`
form a suffix of `W`, then `k ≤ q + 1`. -/
theorem exponent_le {q n k : ℕ} {W Y : List ℕ}
    (hW : W <+: gijswijtPrefix q n) (h : copies k Y <:+ W) (hy : q ∈ Y) :
    k ≤ q + 1 := by
  by_contra! hbig
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨U, V, rfl⟩ := List.append_of_mem hy
  obtain ⟨X, rfl⟩ := h
  rw [copies_add (b := 1), copies_succ 0, copies_zero, List.append_nil] at hW
  simp only [← List.append_assoc] at hW
  let P := X ++ copies k (U ++ q :: V) ++ U
  have hp : P ++ q :: V <+: gijswijtPrefix q n := by simpa only [P] using hW
  have hi : P.length < n := by
    have := hp.length_le
    simp only [prefix_length, List.length_append, List.length_cons] at this
    omega
  have hP : P <+: gijswijtPrefix q n := (List.prefix_append _ _).trans hp
  have hq : q = max q (curlingNumber P) := by
    have hh := get_of_prefix hp (i := P.length) (by simp)
    rw [List.getElem?_append_right (by rfl), Nat.sub_self, List.getElem?_cons_zero,
      prefix_get q hi, ← eq_prefix hP] at hh
    exact Option.some.inj hh
  have hrep : copies k ((q :: V) ++ U) <:+ P := by
    dsimp only [P]
    rw [List.append_assoc, copies_rotate k U (q :: V), ← List.append_assoc]
    exact List.suffix_append _ _
  have := le_curling_of_suffix (by omega : 0 < k) (by simp) hrep
  omega

/-- The list `X ++ copies k Y` has the same entries at the indices `i` and `i + Y.length`
whenever `X.length ≤ i` and `i + Y.length` is below its length. -/
theorem copies_period {X Y : List ℕ} {k i : ℕ}
    (hl : X.length ≤ i) (hr : i + Y.length < (X ++ copies k Y).length) :
    (X ++ copies k Y)[i]? = (X ++ copies k Y)[i + Y.length]? := by
  rw [List.length_append, copies_length] at hr
  rw [List.getElem?_append_right hl, List.getElem?_append_right (by omega),
    copies_get (by omega), copies_get (by omega)]
  rw [show i + Y.length - X.length = (i - X.length) + Y.length by omega, Nat.add_mod_right]

/-- For `i < n * B.length`, the first `i` elements of `copies n B` are
`copies (i / B.length) B` followed by the first `i % B.length` elements of `B`. -/
theorem copies_cut {B : List ℕ} {n i : ℕ} (hi : i < n * B.length) :
    (copies n B).take i = copies (i / B.length) B ++ B.take (i % B.length) := by
  let a := i / B.length
  let r := i % B.length
  have hpos : 0 < B.length := by
    by_contra! h
    simp [show B.length = 0 by omega] at hi
  have ha : a < n := (Nat.div_lt_iff_lt_mul hpos).2 hi
  have hr : r < B.length := Nat.mod_lt _ hpos
  have hir : a * B.length + r = i := by
    simpa only [a, r, Nat.mul_comm a, Nat.add_comm] using Nat.mod_add_div i B.length
  have hn : n = a + (1 + (n - (a + 1))) := by omega
  change (copies n B).take i = copies a B ++ B.take r
  have hli : i = (copies a B).length + r := by rw [copies_length, hir]
  rw [hn, copies_add, Nat.add_comm 1, copies_succ, hli, List.take_append,
    Nat.add_sub_cancel_left, List.take_of_length_le (by omega),
    List.take_append_of_le_length hr.le]

/-- For `i < n * B.length`, the entry of `copies n B ++ T` at index `i` is the entry of
`B` at index `i % B.length`. -/
theorem get_copies_append {B T : List ℕ} {n i : ℕ}
    (h : i < n * B.length) :
    (copies n B ++ T)[i]? = B[i % B.length]? := by
  rw [List.getElem?_append_left (by simpa only [copies_length] using h), copies_get h]

/-- If `copies n Y` is a suffix of `W`, then `W` has the same entries at the indices `i`
and `i + Y.length` whenever `W.length - n * Y.length ≤ i` and `i + Y.length < W.length`. -/
theorem period_index {W Y : List ℕ} {n i : ℕ}
    (h : copies n Y <:+ W) (hl : W.length - n * Y.length ≤ i) (hr : i + Y.length < W.length) :
    W[i]? = W[i + Y.length]? := by
  obtain ⟨X, rfl⟩ := h
  simpa [copies_length] using copies_period (show X.length ≤ i by
    simpa [copies_length] using hl) hr

/-- If `copies k Y` is a suffix of `W`, `q ∉ Y` and `W` has the entry `q` at index `i`, then
`copies k Y` is a suffix of `W.drop (i + 1)`. -/
theorem rep_in_tail {q k i : ℕ} {Y W : List ℕ} (h : copies k Y <:+ W)
    (hY : q ∉ Y) (hi : W[i]? = some q) : copies k Y <:+ W.drop (i + 1) := by
  obtain ⟨X, rfl⟩ := h
  have hi' : i < X.length := by
    by_contra! hle
    rw [List.getElem?_append_right hle] at hi
    exact hY (mem_of_mem_copies (List.mem_of_getElem? hi))
  rw [List.drop_append_of_le_length (by omega)]
  exact List.suffix_append _ _

/-- For `0 < n` and `H < B.length`, dropping the first `n * B.length - H` elements of
`copies n B ++ S` leaves the last `H` elements of `B` followed by `S`. -/
theorem drop_copies_tail {B S : List ℕ} {n H : ℕ} (hn : 0 < n)
    (hH : H < B.length) :
    (copies n B ++ S).drop (n * B.length - H) = B.drop (B.length - H) ++ S := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [copies_add (b := 1), copies_succ 0, copies_zero, List.append_nil,
    Nat.succ_mul, Nat.add_sub_assoc hH.le, ← copies_length, List.append_assoc,
    List.drop_length_add_append, List.drop_append_of_le_length (by omega)]

/-- If `i < j` have the same remainder modulo `L`, then `L ≤ j - i`. This is the subtraction
form of `Nat.ModEq.add_le_of_lt`, which gives `i + L ≤ j`. -/
theorem length_le_of_mod_eq {L i j : ℕ} (hlt : i < j) (h : i % L = j % L) :
    L ≤ j - i := by
  have := Nat.ModEq.add_le_of_lt h hlt
  omega

/-- For `1 ≤ q`, if `x` occurs in `gijswijtPrefix q (n + 1)` but not in `gijswijtPrefix q n`,
then the next term `gijswijtTerm q (n + 2)` is `q`. -/
theorem order_after_first {q n x : ℕ} (hq : 1 ≤ q)
    (hprev : x ∉ gijswijtPrefix q n) (hx : x ∈ gijswijtPrefix q (n + 1)) :
    gijswijtTerm q (n + 2) = q := by
  rw [show n + 2 = (n + 1) + 1 by omega, next_eq_order]
  by_contra! h
  obtain ⟨k, Y, hk, hne, X, hX⟩ := exists_copies_suffix hq h
  have hlast : (gijswijtPrefix q (n + 1))[n]? = some x := by
    simp only [gijswijtPrefix, List.mem_append, List.mem_singleton] at hx
    simpa [hx.resolve_left hprev] using prefix_get q (show n < n + 1 by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [copies_add (b := 1), copies_succ 0, copies_zero, List.append_nil,
    ← List.append_assoc] at hX
  let P := X ++ copies k Y
  change P ++ Y = gijswijtPrefix q (n + 1) at hX
  have hlen := congrArg List.length hX
  simp only [List.length_append, prefix_length] at hlen
  have hYpos := List.length_pos_iff.mpr hne
  have hp : P.length ≤ n := by omega
  have hmem : x ∈ Y := by
    rw [← hX, List.getElem?_append_right hp] at hlast
    exact List.mem_of_getElem? hlast
  have hP : P <+: gijswijtPrefix q (n + 1) := hX ▸ List.prefix_append _ _
  have hmem' : x ∈ P := by
    apply List.mem_append_right
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact (copies_tail Y a).subset hmem
  exact hprev ((prefix_mono q hp).subset (eq_prefix hP ▸ hmem'))

/-- For `1 ≤ u`, the block word `gijswijtBlockWord q (u + 1) a` is `a u` copies of the block
`gijswijtBlock q u` followed by `gijswijtBlockWord q u a`. -/
theorem blockWord_succ (q u : ℕ) (hu : 1 ≤ u) (a : ℕ → ℕ) :
    gijswijtBlockWord q (u + 1) a =
      copies (a u) (gijswijtBlock q u) ++ gijswijtBlockWord q u a := by
  have h : u = (u - 1).succ := by omega
  unfold gijswijtBlockWord
  rw [Nat.add_sub_cancel, h, List.range_succ, List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.map_cons, List.flatten_cons, Nat.succ_eq_add_one, copies]
  rw [show u - 1 + 1 = u by omega]

end

end MetaMathlibExt.Gijswijt
