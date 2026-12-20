/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import MathlibExt.Combinatorics.Enumerative.GijswijtBlockWordCurlingNumber
public import MathlibExt.Combinatorics.Enumerative.GijswijtProperPrefixes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Infix
import Mathlib.Data.List.TakeDrop
import Mathlib.Topology.Order.IntermediateValue

/-!
# Further results on Gijswijt's sequence

Proves the remaining statements from Levi van de Pol, *The Growth Rate of Gijswijt's Sequence*,
Journal of Integer Sequences 28 (2025), Article 25.4.6, culminating in Theorem 1 on the power-tower
growth rate of first occurrences in Gijswijt's sequence.
-/

namespace MetaMathlibExt.GijswijtComplete

private def copies (n : ℕ) (W : List ℕ) : List ℕ :=
  (List.replicate n W).flatten

private theorem copies_zero (W : List ℕ) : copies 0 W = [] := rfl

private theorem copies_succ (n : ℕ) (W : List ℕ) :
    copies (n + 1) W = W ++ copies n W := rfl

private theorem copies_add (a b : ℕ) (W : List ℕ) :
    copies (a + b) W = copies a W ++ copies b W := by
  simp only [copies, List.replicate_add, List.flatten_append]

private theorem copies_length (n : ℕ) (W : List ℕ) :
    (copies n W).length = n * W.length := by
  induction n with
  | zero => simp [copies_zero]
  | succ n ih => rw [copies_succ, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem copies_get {n i : ℕ} {W : List ℕ} (hi : i < n * W.length) :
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

private theorem copies_tail (W : List ℕ) (n : ℕ) : W <:+ copies (n + 1) W := by
  rw [copies_add (b := 1)]
  simpa only [copies_succ 0, copies_zero, List.append_nil] using List.suffix_append (copies n W) W

private theorem prefix_length (q n : ℕ) : (gijswijtPrefix q n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gijswijtPrefix, ih]

private theorem prefix_mono (q : ℕ) {n l : ℕ} (h : n ≤ l) :
    gijswijtPrefix q n <+: gijswijtPrefix q l := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | step _ ih => exact ih.trans (List.prefix_append _ _)

private theorem prefix_take (q : ℕ) {n l : ℕ} (h : n ≤ l) :
    (gijswijtPrefix q l).take n = gijswijtPrefix q n := by
  simpa only [prefix_length] using (List.prefix_iff_eq_take.mp (prefix_mono q h)).symm

private theorem eq_prefix {q n : ℕ} {W : List ℕ} (h : W <+: gijswijtPrefix q n) :
    W = gijswijtPrefix q W.length := by
  have hlen := h.length_le
  rw [prefix_length] at hlen
  rw [List.prefix_iff_eq_take.mp h, prefix_take q hlen, prefix_length]

private theorem get_of_prefix {U W : List ℕ} (h : U <+: W) {i : ℕ} (hi : i < U.length) :
    U[i]? = W[i]? := by
  obtain ⟨T, rfl⟩ := h
  exact (List.getElem?_append_left hi).symm

private theorem prefix_get (q : ℕ) {n i : ℕ} (hi : i < n) :
    (gijswijtPrefix q n)[i]? = some (max q (curlingNumber (gijswijtPrefix q i))) := by
  rw [← get_of_prefix (prefix_mono q (n := i + 1) (by omega)) (by simp [prefix_length])]
  simp [gijswijtPrefix, prefix_length]

private theorem next_eq_order {q n : ℕ} :
    gijswijtTerm q (n + 1) = q ↔ curlingNumber (gijswijtPrefix q n) ≤ q := by
  simp [gijswijtTerm, gijswijtPrefix]

private theorem term_eq_get {q k : ℕ} (hk : 1 ≤ k) :
    (gijswijtPrefix q k)[k - 1]? = some (gijswijtTerm q k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [gijswijtTerm, gijswijtPrefix, prefix_length]

private theorem mem_copies {n q : ℕ} {W : List ℕ} (h : q ∈ copies n W) : q ∈ W := by
  obtain ⟨V, hV, hq⟩ := List.mem_flatten.mp h
  exact (List.eq_of_mem_replicate hV) ▸ hq

private theorem le_curling_of_suffix {n : ℕ} {W Y : List ℕ} (hn : 0 < n) (hY : Y ≠ [])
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

private theorem exists_copies_suffix {W : List ℕ} {b : ℕ} (hb : 1 ≤ b)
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

private theorem can_rotate (n : ℕ) (U V : List ℕ) :
    copies n (U ++ V) ++ U = U ++ copies n (V ++ U) := by
  induction n with
  | zero => simp [copies_zero]
  | succ n ih =>
    rw [copies_succ, copies_succ, List.append_assoc, ih]
    simp only [List.append_assoc]

private theorem exponent_le {q n k : ℕ} {W Y : List ℕ}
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
    rw [List.append_assoc, can_rotate k U (q :: V), ← List.append_assoc]
    exact List.suffix_append _ _
  have := le_curling_of_suffix (by omega : 0 < k) (by simp) hrep
  omega

private theorem copies_period {X Y : List ℕ} {k i : ℕ}
    (hl : X.length ≤ i) (hr : i + Y.length < (X ++ copies k Y).length) :
    (X ++ copies k Y)[i]? = (X ++ copies k Y)[i + Y.length]? := by
  rw [List.length_append, copies_length] at hr
  rw [List.getElem?_append_right hl, List.getElem?_append_right (by omega),
    copies_get (by omega), copies_get (by omega)]
  rw [show i + Y.length - X.length = (i - X.length) + Y.length by omega, Nat.add_mod_right]

private theorem copies_cut {B : List ℕ} {n i : ℕ} (hi : i < n * B.length) :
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

/-- Block invariant for all orders `q ≥ 1`, including the prefix-gap and gap-prefix properties
needed to handle `q = 1` without a separate proof. -/
private structure Block (q : ℕ) (B : List ℕ) (H : ℕ) : Prop where
  prefix_eq : B = gijswijtPrefix q B.length
  curling_le : curlingNumber B ≤ q
  gap_lt : H < B.length
  head_eq : B[0]? = some q
  last_eq : B[B.length - H - 1]? = some q
  tail_ne : ∀ j, B.length - H - 1 < j → B[j]? ≠ some q
  earlier : ∀ i, i < B.length - H - 1 → B[i]? = some q →
    ∃ j, i < j ∧ j ≤ i + H ∧ B[j]? = some q
  prefix_gap : ∀ r, 0 < r → r < B.length → B[r]? = some q →
    ∀ u, u < r → B[u]? = some q → (∀ x, u < x → x < r → B[x]? ≠ some q) →
    ∀ X Z : List ℕ, X ≠ [] → B = X ++ B.take r ++ Z →
      ∀ k, k < r - 1 - u → X[X.length - 1 - k]? ≠ some q
  gap_prefix : ∀ i, i < B.length - H - 1 → B[i]? = some q →
    ∀ L, (∀ x, 1 ≤ x → x ≤ L → B[i + x]? ≠ some q) → B[i + L + 1]? = some q →
    ∀ x, x < L → B[i + 1 + x]? = B[B.length - H + x]?

/-- No run of `H` consecutive non-`q` elements can occur in `B` before position `B.length - H`. -/
private theorem no_early_gap {q H : ℕ} {B : List ℕ} (hB : Block q B H) (hH : 0 < H)
    {s : ℕ} (hs : s + H ≤ B.length) (hno : ∀ x, x < H → B[s + x]? ≠ some q) :
    s = B.length - H := by
  by_contra hne
  have hslt : s < B.length - H := by omega
  have hs0 : 0 < s := by
    by_contra! h0
    have hs0' : s = 0 := by omega
    subst hs0'
    exact hno 0 hH (by simpa using hB.head_eq)
  have hsne : s ≠ B.length - H - 1 := by
    intro heq
    exact hno 0 hH (by simpa [heq] using hB.last_eq)
  have hlt1 : s < B.length - H - 1 := by omega
  have hex : ∃ i < s, B[i]? = some q := ⟨0, hs0, hB.head_eq⟩
  let S := (Finset.range s).filter (fun i => B[i]? = some q)
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs0, hB.head_eq⟩⟩
  let i := S.max' hSne
  have hi_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
  have his : i < s := Finset.mem_range.mp hi_mem.1
  have hiq : B[i]? = some q := hi_mem.2
  obtain ⟨j, hij, hjH, hjq⟩ := hB.earlier i (by omega) hiq
  have hsj : s ≤ j := by
    by_contra! hjs
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjs, hjq⟩
    have := Finset.le_max' S j hj_mem
    omega
  exact hno (j - s) (by omega) (by rwa [show s + (j - s) = j by omega])

private theorem block_one {q : ℕ} (hq : 1 ≤ q) : Block q (gijswijtBlock q 1) 0 := by
  rw [gijswijtBlock_one hq]
  refine ⟨?_, ?_, by simp, rfl, rfl, ?_, by simp, ?_, by simp⟩
  · simp [gijswijtPrefix, curlingNumber_nil, hq]
  · have : curlingNumber [q] = 1 := by
      unfold curlingNumber
      apply le_antisymm ?_ le_sup_right
      refine sup_le (Finset.sup_le ?_) le_rfl
      intro i hi
      have hh := (Finset.mem_filter.mp hi).1
      have := Finset.mem_range.mp hh
      simp only [id_eq, List.length_cons, List.length_nil] at *
      omega
    omega
  · intro j hj
    rw [List.getElem?_eq_none (by change 1 ≤ j; omega)]
    simp
  · intro r hr0 hr
    simp at hr
    omega

private theorem get_copies_append {B T : List ℕ} {n i : ℕ}
    (h : i < n * B.length) :
    (copies n B ++ T)[i]? = B[i % B.length]? := by
  rw [List.getElem?_append_left (by simpa only [copies_length] using h), copies_get h]

private theorem gap_position {q n H i : ℕ} {B T : List ℕ} (hB : Block q B H)
    (hi : i + H < n * B.length) (h : (copies n B ++ T)[i]? = some q)
    (hg : ∀ j, i < j → j ≤ i + H → (copies n B ++ T)[j]? ≠ some q) :
    i % B.length = B.length - H - 1 := by
  rw [get_copies_append (by omega)] at h
  have := hB.gap_lt
  have hrem := Nat.mod_lt i (by omega : 0 < B.length)
  apply le_antisymm
  · by_contra! hgt
    exact hB.tail_ne _ hgt h
  · by_contra! hlt
    obtain ⟨j, hj, hjH, hjq⟩ := hB.earlier _ hlt h
    have hjl := (List.getElem?_eq_some_iff.mp hjq).1
    let j' := i + (j - i % B.length)
    have hj' : j' % B.length = j := by
      have he : j' = B.length * (i / B.length) + j := by
        have := Nat.mod_add_div i B.length
        omega
      rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt hjl]
    exact hg j' (by omega) (by omega) (by rwa [get_copies_append (by omega), hj'])

private theorem period_index {W Y : List ℕ} {n i : ℕ}
    (h : copies n Y <:+ W) (hl : W.length - n * Y.length ≤ i) (hr : i + Y.length < W.length) :
    W[i]? = W[i + Y.length]? := by
  obtain ⟨X, rfl⟩ := h
  simpa [copies_length] using copies_period (show X.length ≤ i by
    simpa [copies_length] using hl) hr

private theorem suffix_of_suffix_of_length {U V W : List ℕ} (hu : U <:+ W) (hv : V <:+ W)
    (h : U.length ≤ V.length) : U <:+ V := by
  rw [List.suffix_iff_eq_drop.mp hu, List.suffix_iff_eq_drop.mp hv,
    show W.length - U.length = W.length - V.length + (V.length - U.length) by
      have := hv.length_le
      omega, ← List.drop_drop]
  exact List.drop_suffix _ _

private theorem copies_last_get {q n H : ℕ} {B T : List ℕ} (hB : Block q B H) (hn : 0 < n) :
    (copies n B ++ T)[n * B.length - H - 1]? = some q := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hg := hB.gap_lt
  rw [Nat.succ_mul]
  have hi : a * B.length + B.length - H - 1 = a * B.length + (B.length - H - 1) := by
    omega
  rw [get_copies_append (by rw [Nat.succ_mul]; omega), hi, Nat.mul_comm a,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  exact hB.last_eq

private theorem copies_tail_get {q n H i : ℕ} {B T : List ℕ} (hB : Block q B H)
    (hl : n * B.length - H - 1 < i) (hu : i < n * B.length) :
    (copies n B ++ T)[i]? ≠ some q := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hu)
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_mul] at hl hu
  have hg := hB.gap_lt
  rw [get_copies_append (by rwa [Nat.succ_mul])]
  have hi : i = a * B.length + (i - a * B.length) := by omega
  rw [hi, mul_comm a B.length, Nat.mul_add_mod, Nat.mod_eq_of_lt (by
    rw [mul_comm B.length a]; omega)]
  rw [mul_comm B.length a]
  exact hB.tail_ne _ (by omega)

private theorem last_gap_period {q H k n : ℕ} {B S Y : List ℕ} (hB : Block q B H)
    (hn : 0 < n) (hS : q ∉ S) (hk : 2 ≤ k)
    (h : copies k Y <:+ copies n B ++ S) (hY : q ∈ Y) :
    let W := copies n B ++ S
    let i := n * B.length - H - 1
    Y.length ≤ i ∧ (i - Y.length) % B.length = B.length - H - 1 ∧
      ∀ j, i ≤ j → j < W.length → W[j - Y.length]? = W[j]? := by
  dsimp only
  let W := copies n B ++ S
  let p := n * B.length
  let i := p - H - 1
  change Y.length ≤ i ∧ (i - Y.length) % B.length = B.length - H - 1 ∧ _
  have hg := hB.gap_lt
  have hp : B.length ≤ p := by
    simpa [p] using Nat.mul_le_mul_right B.length (show 1 ≤ n by omega)
  have hw : W.length = p + S.length := by simp [W, p, copies_length]
  have hq_iff : ∀ j, i < j → W[j]? ≠ some q := by
    intro j hj
    by_cases hjp : j < p
    · exact copies_tail_get hB hj hjp
    · change (copies n B ++ S)[j]? ≠ some q
      rw [List.getElem?_append_right (by simpa [p, copies_length] using not_lt.mp hjp)]
      exact fun hqj => hS (List.mem_of_getElem? hqj)
  have hlast : W[i]? = some q := copies_last_get hB hn
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hy : Y <:+ W := (copies_tail Y a).trans h
  obtain ⟨v, hv⟩ := List.mem_iff_getElem?.mp hY
  have hqv : W[W.length - Y.length + v]? = some q := by
    rw [← List.getElem?_drop, ← List.suffix_iff_eq_drop.mp hy, hv]
  have hid : W.length - Y.length ≤ i := by
    by_contra! hc
    exact hq_iff _ (by omega) hqv
  have hmul : 2 * Y.length ≤ a.succ * Y.length := Nat.mul_le_mul_right _ (by omega)
  have htotal : a.succ * Y.length ≤ W.length := by
    simpa only [copies_length] using h.length_le
  have hshift (j : ℕ) (hl : i ≤ j) (hr : j < W.length) :
      W[j - Y.length]? = W[j]? := by
    have he : j - Y.length + Y.length = j := by omega
    have hper := period_index (W := W) h (i := j - Y.length) (by omega) (by rwa [he])
    simpa only [he] using hper
  refine ⟨by omega, gap_position hB (n := n) (by omega)
    ((hshift _ le_rfl (by omega)).trans hlast) ?_, hshift⟩
  intro j hj hj'
  have hxx := hshift (j + Y.length) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hxx
  exact fun hgq => hq_iff (j + Y.length) (by omega) (hxx.symm.trans hgq)

private theorem glue_no_q {q H : ℕ} {B S Y : List ℕ} (hB : Block q B H)
    (hS : q ∉ S) (hne : S ≠ []) {n : ℕ} (hn : 2 ≤ n)
    (h : copies n Y <:+ copies (q + 1) B ++ S) : q ∉ Y := by
  intro hq
  let W := copies (q + 1) B ++ S
  let p := (q + 1) * B.length
  let i := p - H - 1
  obtain ⟨hd, heq, hshift⟩ :
      Y.length ≤ i ∧ (i - Y.length) % B.length = B.length - H - 1 ∧
        ∀ j, i ≤ j → j < W.length → W[j - Y.length]? = W[j]? :=
    last_gap_period hB (by omega) hS hn h hq
  have hYlen := (List.getElem?_eq_some_iff.mp (List.mem_iff_getElem?.mp hq).choose_spec).1
  have hg := hB.gap_lt
  have hp : B.length ≤ p := by
    simpa [p] using Nat.mul_le_mul_right B.length (show 1 ≤ q + 1 by omega)
  have hw : W.length = p + S.length := by simp [W, p, copies_length]
  have hs : 0 < S.length := List.length_pos_iff.mpr hne
  have hnext : i - Y.length + (H + 1) < p := by omega
  have hh := Nat.mod_add_div (i - Y.length) B.length
  have hnew : (i - Y.length + (H + 1)) % B.length = 0 := by
    rw [show i - Y.length + (H + 1) = B.length * ((i - Y.length) / B.length) + B.length
      by omega, Nat.mul_add_mod, Nat.mod_self]
  have hbad : W[i - Y.length + (H + 1)]? = some q := by
    rw [get_copies_append hnext, hnew, hB.head_eq]
  have hper := hshift (i + (H + 1)) (by omega) (by omega)
  rw [show i + (H + 1) - Y.length = i - Y.length + (H + 1) by omega] at hper
  have hend : i + (H + 1) = p := by omega
  rw [hend] at hper
  have hstart : W[p]? = S[0]? := by
    change (copies (q + 1) B ++ S)[p]? = S[0]?
    rw [List.getElem?_append_right (by simp [copies_length, p]), copies_length]
    simp [p]
  exact hS (List.mem_of_getElem? (hstart.symm.trans (hper.symm.trans hbad)))

private theorem rep_in_tail {q k i : ℕ} {Y W : List ℕ} (h : copies k Y <:+ W)
    (hY : q ∉ Y) (hi : W[i]? = some q) : copies k Y <:+ W.drop (i + 1) := by
  obtain ⟨X, rfl⟩ := h
  have hi' : i < X.length := by
    by_contra! hle
    rw [List.getElem?_append_right hle] at hi
    exact hY (mem_copies (List.mem_of_getElem? hi))
  rw [List.drop_append_of_le_length (by omega)]
  exact List.suffix_append _ _

private theorem drop_copies_tail {B S : List ℕ} {n H : ℕ} (hn : 0 < n)
    (hH : H < B.length) :
    (copies n B ++ S).drop (n * B.length - H) = B.drop (B.length - H) ++ S := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [copies_add (b := 1), copies_succ 0, copies_zero, List.append_nil,
    Nat.succ_mul, Nat.add_sub_assoc hH.le, ← copies_length, List.append_assoc,
    List.drop_length_add_append, List.drop_append_of_le_length (by omega)]

private theorem length_le_of_mod_eq {L i j : ℕ} (hlt : i < j) (h : i % L = j % L) :
    L ≤ j - i := by
  have ha := Nat.mod_add_div i L
  have hb := Nat.mod_add_div j L
  have hdiv : i / L < j / L := by
    have := Nat.div_le_div_right (c := L) hlt.le
    by_contra! h'
    rw [show i / L = j / L by omega] at ha
    omega
  have hm := Nat.mul_le_mul_left L (show i / L + 1 ≤ j / L by omega)
  rw [Nat.mul_add, Nat.mul_one] at hm
  omega

private theorem curling_copies_le {q n H : ℕ} {B : List ℕ} (hB : Block q B H)
    (hq : 1 ≤ q) (hn : 0 < n) : curlingNumber (copies n B) ≤ max q n := by
  by_contra! h
  obtain ⟨k, Y, hk, hY, hs⟩ := exists_copies_suffix (hq.trans (le_max_left _ _)) h
  let i := n * B.length - H - 1
  have hg := hB.gap_lt
  have hp : B.length ≤ n * B.length := by
    simpa using Nat.mul_le_mul_right B.length (show 1 ≤ n by omega)
  have hlast : (copies n B)[i]? = some q := by simpa only [List.append_nil] using
    (copies_last_get (T := []) hB hn)
  by_cases hyq : q ∈ Y
  · have hs' : copies k Y <:+ copies n B ++ [] := by simpa only [List.append_nil] using hs
    obtain ⟨hid, heq, _⟩ :
        Y.length ≤ i ∧ (i - Y.length) % B.length = B.length - H - 1 ∧ _ :=
      last_gap_period hB hn (S := []) (by simp) (by omega) hs' hyq
    have himod : i % B.length = B.length - H - 1 := by
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simp only [i, Nat.succ_mul]
      rw [show a * B.length + B.length - H - 1 =
        B.length * a + (B.length - H - 1) by rw [Nat.mul_comm a]; omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hpos : 0 < Y.length := List.length_pos_iff.mpr hY
    have hd := length_le_of_mod_eq (by omega) (heq.trans himod.symm)
    have hklen := Nat.mul_le_mul_left k (show B.length ≤ Y.length by omega)
    have hlt := Nat.mul_lt_mul_of_pos_right (show n < k by omega) (by omega : 0 < B.length)
    have htotal := hs.length_le
    rw [copies_length, copies_length] at htotal
    omega
  · have hsub := rep_in_tail hs hyq hlast
    have hsub' : copies k Y <:+ B.drop (B.length - H) := by
      have heq : i + 1 = n * B.length - H := by omega
      rw [heq] at hsub
      have he := drop_copies_tail (S := []) hn hg
      simp only [List.append_nil] at he
      rwa [he] at hsub
    have hlow := le_curling_of_suffix (by omega) hY (hsub'.trans (List.drop_suffix _ _))
    have := hB.curling_le
    omega

private theorem take_block_eq {q H r : ℕ} {B : List ℕ} (hB : Block q B H)
    (hr : r ≤ B.length) : B.take r = gijswijtPrefix q r :=
  (congrArg (List.take r) hB.prefix_eq).trans (prefix_take q hr)

/-- Handles the `q = 1, a = 1, k = 2, r ≤ d < r + H + 1` square case in `curling_partial_le`. -/
private theorem no_square_partial {H r d : ℕ} {B Y : List ℕ} (hB : Block 1 B H)
    (hr0 : 0 < r) (hr : r < B.length) (hcurl : curlingNumber (B.take r) ≤ 1)
    (hd : d = Y.length) (hdB : d < B.length) (hHd : H < d) (hrd : r ≤ d)
    (hdlt : d < r + H + 1) (hs : copies 2 Y <:+ copies 1 B ++ B.take r) : False := by
  have h1B : copies 1 B = B := by simp [copies]
  rw [h1B] at hs
  let p := B.length
  let i := p - H - 1
  have hg := hB.gap_lt
  have hBr : B[r]? = some 1 := by
    have hget := (congrArg (fun l : List ℕ => l[r]?) hB.prefix_eq).trans (prefix_get 1 hr)
    rw [← take_block_eq hB hr.le] at hget
    simpa [max_eq_left hcurl] using hget
  have hY2 : Y ++ Y <:+ B ++ B.take r := by
    simpa [copies] using hs
  have hlenY : 2 * d ≤ p + r := by
    have := hY2.length_le
    simp only [List.length_append, List.length_take, min_eq_left hr.le] at this
    omega
  -- Write `Y = U ++ B.take r` with `U.length = d - r`.
  let L2 := d - r
  let U := Y.take L2
  have hYsplit : Y = U ++ B.take r := by
    have hYr : B.take r <:+ Y := by
      have hY_suf : Y <:+ B ++ B.take r := (List.suffix_append Y Y).trans hY2
      exact suffix_of_suffix_of_length (List.suffix_append B (B.take r)) hY_suf
        (by simp [hr.le]; omega)
    obtain ⟨V, hV⟩ := hYr
    have hVlen : V.length = L2 := by
      have := congrArg List.length hV
      simp only [List.length_append, List.length_take, min_eq_left hr.le] at this
      omega
    have hVU : V = U := by
      dsimp only [U]
      rw [← hV, List.take_append_of_le_length (by omega), ← hVlen, List.take_length]
    rw [← hVU, hV]
  have hUlen : U.length = L2 := by simp [U, L2]; omega
  -- Cancel `B.take r` on the right: `U ++ B.take r ++ U <:+ B`.
  have hBsuf : U ++ B.take r ++ U <:+ B := by
    obtain ⟨X, hX⟩ := hY2
    rw [hYsplit] at hX
    have hX' : (X ++ (U ++ B.take r ++ U)) ++ B.take r = B ++ B.take r := by
      simpa only [List.append_assoc] using hX
    exact ⟨X, List.append_inj_left' hX' rfl⟩
  have hL2pos : 0 < L2 := by
    by_contra! h0
    have hL20 : L2 = 0 := by omega
    have hUnil : U = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hUnil, List.nil_append, List.append_nil] at hBsuf
    -- Then `B.take r <:+ B` with `r = d > H`, so `B.drop (p - H)` occurs in `B.take r`
    -- strictly before `p - H`, contradicting `no_early_gap`.
    have hHpos : 0 < H := by
      by_contra! hH0
      have hH0' : H = 0 := by omega
      have hB1 : B.length = 1 := by
        have := hB.last_eq
        have := hB.earlier
        -- If `H = 0`, `B.length - 1 = 0` or `B[0] = 1` gives `j ≤ 0`, impossible.
        by_contra! hne
        have hlt : 0 < B.length - H - 1 := by omega
        obtain ⟨j, hj, hj0, _⟩ := hB.earlier 0 hlt hB.head_eq
        omega
      omega
    have hno : ∀ x, x < H → B[r - H + x]? ≠ some 1 := by
      intro x hx
      have hget1 : (B.take r)[r - H + x]? = B[r - H + x]? :=
        List.getElem?_take_of_lt (by omega)
      have hget2 : (B.take r)[r - H + x]? = B[p - r + (r - H + x)]? := by
        rw [List.suffix_iff_eq_drop.mp hBsuf, List.getElem?_drop]
        simp [p, hr.le]
      rw [← hget1, hget2, show p - r + (r - H + x) = p - H + x by omega]
      exact hB.tail_ne _ (by omega)
    have := no_early_gap hB hHpos (s := r - H) (by omega) hno
    omega
  have hL2lt : L2 < H := by
    by_contra! hge
    have hL2H : L2 = H := by omega
    have hHpos : 0 < H := by omega
    have ⟨X, hX⟩ := hBsuf
    have hXlen : X.length = p - (L2 + r + L2) := by
      have := congrArg List.length hX
      simp only [List.length_append, hUlen, List.length_take, min_eq_left hr.le] at this
      omega
    have hUeq : U = B.drop (p - H) := by
      have hUsuf : U <:+ B := (List.suffix_append (U ++ B.take r) U).trans hBsuf
      rw [List.suffix_iff_eq_drop.mp hUsuf, hUlen, hL2H]
    have hno : ∀ x, x < H → B[X.length + x]? ≠ some 1 := by
      intro x hx
      have : B[X.length + x]? = U[x]? := by
        rw [← hX, List.append_assoc, List.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)]
      rw [this, hUeq, List.getElem?_drop]
      exact hB.tail_ne _ (by omega)
    have := no_early_gap hB hHpos (s := X.length) (by omega) hno
    omega
  -- Now `0 < L2 < H`, so `L1 := H - L2 > 0`.
  let L1 := H - L2
  have hL1pos : 0 < L1 := by omega
  have hL1lt : L1 < r := by omega
  let u := r - 1 - L1
  have hu : u < r := by omega
  have hBrU : B.take r ++ U <:+ B := by
    obtain ⟨X, hX⟩ := hBsuf
    exact ⟨X ++ U, by simpa only [List.append_assoc] using hX⟩
  have hget_suf (k : ℕ) (hk : k < r + L2) :
      (B.take r ++ U)[k]? = B[p - (r + L2) + k]? := by
    have hlen' : (B.take r ++ U).length = r + L2 := by
      simp [List.length_take, min_eq_left hr.le, hUlen]
    rw [List.suffix_iff_eq_drop.mp hBrU, hlen', List.getElem?_drop]
  have hBu : B[u]? = some 1 := by
    have h1 : B[u]? = (B.take r ++ U)[u]? := by
      rw [List.getElem?_append_left (by simp [hr.le]; omega), List.getElem?_take_of_lt hu]
    rw [h1, hget_suf u (by omega), show p - (r + L2) + u = p - H - 1 by omega]
    exact hB.last_eq
  have hBno : ∀ x, u < x → x < r → B[x]? ≠ some 1 := by
    intro x hux hxr
    have h1 : B[x]? = (B.take r ++ U)[x]? := by
      rw [List.getElem?_append_left (by simp [hr.le]; omega), List.getElem?_take_of_lt hxr]
    rw [h1, hget_suf x (by omega)]
    exact hB.tail_ne _ (by omega)
  -- Decompose `B = X' ++ B.take r ++ U` where `X' = X ++ U ≠ []`.
  obtain ⟨X0, hX0⟩ := hBsuf
  let X' := X0 ++ U
  have hX'ne : X' ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp [X', hUlen] at this
    omega
  have hBX' : B = X' ++ B.take r ++ U :=
    hX0.symm.trans (by simp [X', List.append_assoc])
  have hX'len : X'.length = p - (r + L2) := by
    have := congrArg List.length hBX'
    simp only [List.length_append, List.length_take, min_eq_left hr.le, hUlen] at this
    omega
  -- By `hB.prefix_gap`, the last `L1` elements of `X'` are all `≠ 1`.
  have hX'noL1 : ∀ k, k < L1 → X'[X'.length - 1 - k]? ≠ some 1 := by
    have := hB.prefix_gap r hr0 hr hBr u hu hBu hBno X' U hX'ne hBX'
    rwa [show r - 1 - u = L1 by omega] at this
  -- Also `U <:+ X'`, and `U = B.drop (p - L2)` has all elements `≠ 1`.
  have hUno : ∀ k, k < L2 → X'[X'.length - 1 - k]? ≠ some 1 := by
    intro k hk
    have hgetX : X'[X'.length - 1 - k]? = U[L2 - 1 - k]? := by
      dsimp only [X']
      rw [List.length_append, hUlen,
        show X0.length + L2 - 1 - k = X0.length + (L2 - 1 - k) by omega,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    have hgetU : U[L2 - 1 - k]? = B[p - L2 + (L2 - 1 - k)]? := by
      have hUsuf : U <:+ B :=
        (List.suffix_append (X' ++ B.take r) U).trans ⟨[], by simpa using hBX'.symm⟩
      rw [List.suffix_iff_eq_drop.mp hUsuf, hUlen, List.getElem?_drop]
    rw [hgetX, hgetU]
    exact hB.tail_ne _ (by omega)
  -- Find the last `1` in `X'`.
  have hX'0 : X'[0]? = some 1 := by
    have hpre : X' <+: B := ⟨B.take r ++ U, by simpa only [List.append_assoc] using hBX'.symm⟩
    rw [get_of_prefix hpre (List.length_pos_iff.mpr hX'ne)]
    exact hB.head_eq
  let S := (Finset.range X'.length).filter (fun j => B[j]? = some 1)
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (List.length_pos_iff.mpr hX'ne), hB.head_eq⟩⟩
  let j0 := S.max' hSne
  have hj0_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
  have hj0lt : j0 < X'.length := Finset.mem_range.mp hj0_mem.1
  have hj0q : B[j0]? = some 1 := hj0_mem.2
  -- Let `Lk = X'.length - 1 - j0`. Then `B[j0 + 1 .. X'.length - 1]` has no `1`,
  -- and `B[X'.length] = (B.take r)[0] = 1`.
  let Lk := X'.length - 1 - j0
  have hX'pre : X' <+: B := ⟨B.take r ++ U, by simpa only [List.append_assoc] using hBX'.symm⟩
  have hBX'at : B[X'.length]? = some 1 := by
    rw [hBX', List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_append_left (by simp [hr.le]; omega), List.getElem?_take_of_lt hr0]
    exact hB.head_eq
  have hL1le : L1 ≤ Lk := by
    by_contra! hlt
    have := hX'noL1 Lk hlt
    rw [get_of_prefix hX'pre (by omega), show X'.length - 1 - Lk = j0 by omega] at this
    exact this hj0q
  have hL2le : L2 ≤ Lk := by
    by_contra! hlt
    have := hUno Lk hlt
    rw [get_of_prefix hX'pre (by omega), show X'.length - 1 - Lk = j0 by omega] at this
    exact this hj0q
  have hno_between : ∀ x, 1 ≤ x → x ≤ Lk → B[j0 + x]? ≠ some 1 := by
    intro x hx1 hxL hq
    have hmem : j0 + x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
    have := Finset.le_max' S (j0 + x) hmem
    omega
  have hLk_lt : Lk < H := by
    obtain ⟨j1, hj1, hj1H, hj1q⟩ := hB.earlier j0 (by omega) hj0q
    by_contra! hge
    exact hno_between (j1 - j0) (by omega) (by omega) (by rwa [show j0 + (j1 - j0) = j1 by omega])
  -- By `hB.gap_prefix`, `B[j0 + 1 + x] = B[p - H + x]` for all `x < Lk`.
  have hgp := hB.gap_prefix j0 (by omega) hj0q Lk hno_between
    (by rwa [show j0 + Lk + 1 = X'.length by omega])
  -- Let `V = B.drop (p - (H - Lk))` (length `H - Lk > 0`).
  -- We show `copies 2 V <:+ B`, contradicting `curlingNumber B ≤ 1`!
  let lenV := H - Lk
  have hlenV : 0 < lenV := by omega
  let V := B.drop (p - lenV)
  have hVlen : V.length = lenV := by simp [V, p]; omega
  have hVne : V ≠ [] := List.length_pos_iff.mp (by omega)
  have h2V : copies 2 V <:+ B := by
    rw [List.suffix_iff_eq_drop, copies_length, hVlen]
    apply List.ext_getElem?
    intro x
    by_cases hx : x < 2 * lenV
    · rw [List.getElem?_drop, copies_get (by rwa [hVlen]), hVlen, List.getElem?_drop]
      by_cases hx1 : x < lenV
      · rw [Nat.mod_eq_of_lt hx1]
        -- Left side is `B[p - 2 * lenV + x]`, which is `B[p - H + (Lk - lenV + x)]`!
        -- Wait: `p - 2 * lenV + x = p - H + (Lk - lenV + x)` only if `lenV ≤ Lk`!
        -- Instead, `p - 2 * lenV + x = p - H + (H - 2 * lenV + x)`!
        -- Check: `H - lenV = Lk`, and `V` is a suffix of `U` (since `lenV = H - Lk ≤ H - L1 = L2`),
        -- so `B[p - lenV + x] = U[L2 - lenV + x] = X'[X'.length - lenV + x]`
        -- `= B[p - H + (Lk - lenV + x)] = B[p - 2 * lenV + x]`!
        have hlenV_le_L2 : lenV ≤ L2 := by omega
        have hlenV_le_Lk : lenV ≤ Lk := by omega
        have hstep1 : B[p - lenV + x]? = U[L2 - lenV + x]? := by
          have hUsuf : U <:+ B := (List.suffix_append (X' ++ B.take r) U).trans
            ⟨[], by simpa using hBX'.symm⟩
          rw [List.suffix_iff_eq_drop.mp hUsuf, hUlen, List.getElem?_drop,
            show p - L2 + (L2 - lenV + x) = p - lenV + x by omega]
        have hstep2 : U[L2 - lenV + x]? = B[j0 + 1 + (Lk - lenV + x)]? := by
          have hgetX : X'[X'.length - lenV + x]? = U[L2 - lenV + x]? := by
            dsimp only [X']
            rw [List.length_append, hUlen,
              show X0.length + L2 - lenV + x = X0.length + (L2 - lenV + x) by omega,
              List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
          rw [← hgetX, get_of_prefix hX'pre (by omega),
            show X'.length - lenV + x = j0 + 1 + (Lk - lenV + x) by omega]
        have hstep3 : B[j0 + 1 + (Lk - lenV + x)]? = B[p - H + (Lk - lenV + x)]? :=
          hgp (Lk - lenV + x) (by omega)
        rw [hstep1, hstep2, hstep3, show p - H + (Lk - lenV + x) = p - 2 * lenV + x by omega]
      · have hx2 : x % lenV = x - lenV := by
          conv_lhs => rw [show x = lenV + (x - lenV) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hx2, show p - 2 * lenV + x = p - lenV + (x - lenV) by omega]
    · rw [List.getElem?_eq_none (by simp [copies_length, hVlen]; omega),
        List.getElem?_eq_none (by simp; omega)]
  have hlow := le_curling_of_suffix (by omega : 0 < 2) hVne h2V
  have := hB.curling_le
  omega

private theorem curling_partial_le {q a H r : ℕ} {B : List ℕ} (hq : 1 ≤ q)
    (hB : Block q B H) (ha : a ≤ q) (hr0 : 0 < r) (hr : r < B.length)
    (hw : copies a B ++ B.take r <+: gijswijtPrefix q (a * B.length + r)) :
    curlingNumber (copies a B ++ B.take r) ≤ max q (curlingNumber (B.take r)) := by
  let L := B.take r
  let W := copies a B ++ L
  let p := a * B.length
  have hL : L.length = r := by simp [L, hr.le]
  have hW : W.length = p + r := by simp [W, p, copies_length, hL]
  by_contra! h
  obtain ⟨k, Y, hk, hY, hs⟩ := exists_copies_suffix (W := W)
    (show 1 ≤ max q (curlingNumber L) from hq.trans (le_max_left _ _)) h
  let d := Y.length
  let s := W.length - k * d
  have hd : 0 < d := List.length_pos_iff.mpr hY
  have hkq : q + 1 ≤ k := (le_max_left q (curlingNumber L)).trans_lt hk
  have htotal : k * d ≤ W.length := by simpa only [copies_length] using hs.length_le
  have hsmall : d < B.length := by
    by_contra! hbig
    have h1 := Nat.mul_le_mul_left k hbig
    have h2 := Nat.mul_le_mul_right B.length hkq
    have h3' := Nat.mul_le_mul_right B.length (show a + 1 ≤ q + 1 by omega)
    rw [Nat.add_mul, one_mul] at h3'
    omega
  have hshort : r < k * d := by
    by_contra! hlong
    have hsub : copies k Y <:+ L := suffix_of_suffix_of_length hs (List.suffix_append _ _)
      (by rwa [copies_length, hL])
    have hlo := le_curling_of_suffix (by omega) hY hsub
    omega
  have hpos : a > 0 := Nat.pos_of_ne_zero (by
    rintro rfl
    simp [p] at hW
    omega)
  have hp : B.length ≤ p := by
    simpa [p] using Nat.mul_le_mul_right B.length (show 1 ≤ a by omega)
  let i := p - H - 1
  have hg := hB.gap_lt
  have hlast : W[i]? = some q := copies_last_get hB hpos
  have hgap (j : ℕ) (hj : i < j) (hjp : j < p) : W[j]? ≠ some q :=
    copies_tail_get (n := a) hB hj hjp
  have hboundary : W[p]? = some q := by
    change (copies a B ++ L)[p]? = some q
    rw [List.getElem?_append_right (by simp [copies_length, p]), copies_length]
    simpa [p, L, List.getElem?_take_of_lt hr0] using hB.head_eq
  have hper (j : ℕ) (hl : s ≤ j) (hr' : j + d < W.length) :
      W[j]? = W[j + d]? := period_index hs hl hr'
  have hnot_before (hleft : s ≤ p - d) (hpd : d ≤ p) : H < d := by
    by_contra! hle
    have hh := hper (p - d) hleft (by omega)
    rw [show p - d + d = p by omega, hboundary] at hh
    exact hgap _ (by omega) (by omega) hh
  have hgap_mod (j : ℕ) (hj : j + H < W.length) (hjq : W[j]? = some q)
      (hjH : ∀ x, j < x → x ≤ j + H → W[x]? ≠ some q) :
      j % B.length = B.length - H - 1 := by
    let C := copies (a + 1) B ++ []
    have hpre : W <+: C := by
      dsimp only [W, C]
      rw [List.append_nil, copies_add (b := 1), copies_succ 0, copies_zero, List.append_nil]
      obtain ⟨T, hT⟩ := List.take_prefix r B
      exact ⟨T, by rw [List.append_assoc, show L ++ T = B from hT]⟩
    apply gap_position (T := []) hB (n := a + 1) (by rw [Nat.add_mul, one_mul]; omega)
    · rwa [← get_of_prefix hpre (by omega)]
    · intro x hx hx'
      rw [← get_of_prefix hpre (by omega)]
      exact hjH x hx hx'
  by_cases hsi : s ≤ i
  · have hi := hgap_mod i (by omega) hlast (fun j hj _ => hgap j hj (by omega))
    by_cases hdr : d < r
    · have hj := hgap_mod (i + d) (by omega) ((hper i hsi (by omega)).symm.trans hlast) (by
        intro j hj hj'
        have he := hper (j - d) (by omega) (by omega)
        rw [show j - d + d = j by omega] at he
        exact fun Hq => hgap (j - d) (by omega) (by omega) (he.trans Hq))
      have hh := length_le_of_mod_eq (by omega) (hi.trans hj.symm)
      omega
    · have h2d : 2 * d ≤ k * d := Nat.mul_le_mul_right _ (by omega)
      have hHd := hnot_before (by omega) (by omega)
      by_cases hsid : s + d ≤ i
      · have hshift (j : ℕ) (hj : i ≤ j) (hj' : j ≤ i + H) : W[j - d]? = W[j]? := by
          have hh := hper (j - d) (by omega) (by omega)
          rwa [show j - d + d = j by omega] at hh
        have hj := hgap_mod (i - d) (by omega) ((hshift i le_rfl (by omega)).trans hlast) (by
          intro j hj hj'
          have he := hshift (j + d) (by omega) (by omega)
          rw [Nat.add_sub_cancel] at he
          exact fun Hq => hgap (j + d) (by omega) (by omega) (he.symm.trans Hq))
        have hh := length_le_of_mod_eq (by omega) (hj.trans hi.symm)
        omega
      · -- Only possible when `k = 2`, hence `q = 1` and `a = 1`.
        have hk2 : k = 2 := by
          by_contra! hne
          have h3d : 3 * d ≤ k * d := Nat.mul_le_mul_right _ (by omega)
          omega
        have hq1 : q = 1 := by omega
        have ha1 : a = 1 := by omega
        subst hq1; subst ha1; subst hk2
        have hcurlL : curlingNumber (B.take r) ≤ 1 := by
          have := lt_of_le_of_lt (le_max_right 1 (curlingNumber L)) hk
          change curlingNumber L ≤ 1
          omega
        exact no_square_partial hB hr0 hr hcurlL rfl hsmall hHd (by omega) (by omega) hs
  · have h2d : 2 * d ≤ k * d := Nat.mul_le_mul_right _ (by omega)
    have hjp : p < s + d := by
      by_contra! hc
      exact hgap (p - d) (by omega) (by omega) (by
        have hh := hper (p - d) (by omega) (by omega)
        rwa [show p - d + d = p by omega, hboundary] at hh)
    have hdr : d < r := by
      by_contra! hc
      have hs' : s ≤ p - d := by omega
      have hh := hper (p - d) hs' (by omega)
      rw [show p - d + d = p by omega, hboundary] at hh
      exact hgap _ (by omega) (by omega) hh
    have hj : s + d < W.length := by omega
    let t := max q (curlingNumber (gijswijtPrefix q s))
    have ht : W[s]? = some t := by
      have hh : s < (copies a B ++ B.take r).length := by change s < W.length; omega
      exact (get_of_prefix hw hh).trans (prefix_get q (by omega))
    have htq : q < t := by
      have hne := hgap s (by omega) (by omega)
      have hle : q ≤ t := le_max_left _ _
      rw [ht] at hne
      exact lt_of_le_of_ne hle (fun ht => hne (by rw [← ht]))
    let v := s + d - p
    have hv : v < r := by omega
    have hvget : W[s + d]? = B[v]? := by
      change (copies a B ++ L)[s + d]? = B[v]?
      rw [List.getElem?_append_right (by simpa [copies_length, p] using hjp.le)]
      simpa [v, L, copies_length, p] using List.getElem?_take_of_lt (l := B) hv
    have ht' : B[v]? = some t := hvget.symm.trans ((hper s le_rfl hj).symm.trans ht)
    have hv' : B[v]? = some (max q (curlingNumber (B.take v))) := by
      rw [take_block_eq hB (by omega)]
      exact (congrArg (fun l : List ℕ => l[v]?) hB.prefix_eq).trans (prefix_get q (by omega))
    have hvhigh : q < curlingNumber (B.take v) := by
      have h := Option.some.inj (ht'.symm.trans hv')
      omega
    have hYq : q ∈ Y := by
      have hsub : (W.drop s)[p - s]? = some q := by
        rw [List.getElem?_drop, show s + (p - s) = p by omega, hboundary]
      have hEq : W.drop s = copies k Y := by
        simpa only [copies_length, s, d] using (List.suffix_iff_eq_drop.mp hs).symm
      rw [hEq] at hsub
      exact mem_copies (List.mem_of_getElem? hsub)
    have hkcap := exponent_le hw hs hYq
    have hlocal : B.take v <:+ Y := by
      obtain ⟨X, hx⟩ := hs
      have hX : X.length = s := by
        have hh := congrArg List.length hx
        simp only [List.length_append, copies_length] at hh
        dsimp only [s, d]
        omega
      have htaken : W.take (s + d) = X ++ Y := by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [← hx, copies_succ, ← List.append_assoc, ← hX]
        simpa only [List.length_append, d] using
          (List.take_append_length (l₁ := X ++ Y) (l₂ := copies n Y))
      have hdrop : (W.take (s + d)).drop p = B.take v := by
        change ((copies a B ++ L).take (s + d)).drop p = _
        have hp' : (copies a B).length = p := copies_length _ _
        rw [List.take_append, List.take_of_length_le (by omega), hp', ← hp', List.drop_left,
          hp', List.take_take]
        exact congrArg (fun n => B.take n) (min_eq_left hv.le)
      rw [htaken] at hdrop
      have hp' : p = X.length + (p - X.length) := by omega
      rw [hp', List.drop_length_add_append] at hdrop
      rw [← hdrop]
      exact List.drop_suffix _ _
    have hYsuffix : Y <:+ W := by
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact (copies_tail Y a).trans hs
    have hYlocal : Y <:+ L := suffix_of_suffix_of_length hYsuffix (List.suffix_append _ _)
      (by rw [hL]; omega)
    have hlow := curlingNumber_le_of_suffix (hlocal.trans hYlocal)
    omega

private theorem copies_prefix_eq {q H : ℕ} {B : List ℕ} (hq : 1 ≤ q)
    (hB : Block q B H) : copies (q + 1) B = gijswijtPrefix q ((q + 1) * B.length) := by
  let W := copies (q + 1) B
  have hlen : W.length = (q + 1) * B.length := copies_length _ _
  have hpos : 0 < B.length := Nat.zero_lt_of_lt hB.gap_lt
  suffices ∀ i ≤ W.length, W.take i = gijswijtPrefix q i by
    rw [← hlen]
    simpa only [List.take_length] using this W.length le_rfl
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    let a := i / B.length
    let r := i % B.length
    have hi' : i < (q + 1) * B.length := by omega
    have ha : a ≤ q := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos).mpr hi')
    have hr : r < B.length := Nat.mod_lt _ hpos
    have hir : a * B.length + r = i := by
      simpa [a, r, Nat.mul_comm a, Nat.add_comm] using Nat.mod_add_div i B.length
    have htaken := (copies_cut hi').symm.trans (ih (by omega))
    change copies a B ++ B.take r = gijswijtPrefix q i at htaken
    have hrEq := take_block_eq hB hr.le
    have hlocal : B[r]? = some (max q (curlingNumber (B.take r))) := by
      rw [hrEq]
      exact (congrArg (fun l : List ℕ => l[r]?) hB.prefix_eq).trans (prefix_get q hr)
    have hmax : max q (curlingNumber (gijswijtPrefix q i)) =
        max q (curlingNumber (B.take r)) := by
      rw [← htaken]
      apply le_antisymm
      · apply max_le (le_max_left _ _)
        by_cases hzero : r = 0
        · have hlow : curlingNumber (copies a B) ≤ q := by
            by_cases ha0 : a = 0
            · simp [ha0, copies_zero, curlingNumber_nil, hq]
            · exact (curling_copies_le hB hq (Nat.pos_of_ne_zero ha0)).trans
                (max_le le_rfl ha)
          simpa only [hzero, List.take_zero, List.append_nil] using
            hlow.trans (le_max_left q (curlingNumber []))
        · have hp : copies a B ++ B.take r <+: gijswijtPrefix q (a * B.length + r) := by
            rw [hir, htaken]
          exact curling_partial_le hq hB ha (by omega) hr hp
      · exact max_le_max_left _ (curlingNumber_le_of_suffix (List.suffix_append _ _))
    rw [List.take_add_one, copies_get hi', ih (by omega), gijswijtPrefix]
    change gijswijtPrefix q i ++ (B[r]?).toList = _
    rw [hlocal, ← hmax]
    rfl

private theorem glue_curling {q H : ℕ} {B S : List ℕ} (hq : 1 ≤ q) (hB : Block q B H)
    (hS : q ∉ S) (hne : S ≠ []) :
    max q (curlingNumber (copies (q + 1) B ++ S)) =
      max q (curlingNumber (B.drop (B.length - H) ++ S)) := by
  let W := copies (q + 1) B ++ S
  let T := B.drop (B.length - H) ++ S
  let i := (q + 1) * B.length - H - 1
  have hg := hB.gap_lt
  have hp : B.length ≤ (q + 1) * B.length := by
    simpa using Nat.mul_le_mul_right B.length (show 1 ≤ q + 1 by omega)
  have hdrop : W.drop (i + 1) = T := by
    have hindex : i + 1 = (q + 1) * B.length - H := by omega
    rw [hindex]
    exact drop_copies_tail (by omega) hg
  change max q (curlingNumber W) = max q (curlingNumber T)
  apply le_antisymm
  · apply max_le (le_max_left _ _)
    by_contra! h
    obtain ⟨k, Y, hk, hY, hs⟩ := exists_copies_suffix (hq.trans (le_max_left _ _)) h
    have hqY := glue_no_q hB hS hne (by omega) hs
    have hsub := rep_in_tail hs hqY (copies_last_get hB (by omega))
    change copies k Y <:+ W.drop (i + 1) at hsub
    rw [hdrop] at hsub
    have := le_curling_of_suffix (by omega) hY hsub
    omega
  · rw [← hdrop]
    exact max_le_max_left _ (curlingNumber_le_of_suffix (List.drop_suffix _ _))

private theorem copies_next {q H : ℕ} {B : List ℕ} (hq : 1 ≤ q) (hB : Block q B H) :
    curlingNumber (copies (q + 1) B) = q + 1 := by
  have hne : B ≠ [] := List.length_pos_iff.mp (Nat.zero_lt_of_lt hB.gap_lt)
  exact le_antisymm ((curling_copies_le hB hq (by omega)).trans (max_le (by omega) le_rfl))
    (le_curling_of_suffix (by omega) hne ⟨[], by simp⟩)

private theorem block_extend {q H : ℕ} {B S : List ℕ}
    (hB : Block q B H) (hS : q ∉ S) (hne : S ≠ [])
    (hW : copies (q + 1) B ++ S =
      gijswijtPrefix q ((copies (q + 1) B ++ S).length))
    (hcurl : curlingNumber (copies (q + 1) B ++ S) ≤ q) :
    Block q (copies (q + 1) B ++ S) (H + S.length) := by
  let W := copies (q + 1) B ++ S
  let p := (q + 1) * B.length
  have hlen : W.length = p + S.length := by simp [W, p, copies_length]
  have hSpos : 0 < S.length := List.length_pos_iff.mpr hne
  have hp : B.length ≤ p := by
    simpa [p] using Nat.mul_le_mul_right B.length (show 1 ≤ q + 1 by omega)
  have hg := hB.gap_lt
  have hi : W.length - (H + S.length) - 1 = p - H - 1 := by omega
  have hW_tail_ne : ∀ j, p - H - 1 < j → W[j]? ≠ some q := by
    intro j hj
    by_cases hj' : j < p
    · exact copies_tail_get hB hj hj'
    · change (copies (q + 1) B ++ S)[j]? ≠ some q
      rw [List.getElem?_append_right (by simpa [copies_length, p] using not_lt.mp hj')]
      exact fun hqj => hS (List.mem_of_getElem? hqj)
  change Block q W (H + S.length)
  refine ⟨hW, hcurl, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [get_copies_append (by omega), Nat.zero_mod, hB.head_eq]
  · rw [hi]
    exact copies_last_get hB (by omega)
  · rw [hi]; exact hW_tail_ne
  · rw [hi]
    intro j hj hjq
    rw [get_copies_append (by omega)] at hjq
    let r := j % B.length
    have hr : r < B.length := Nat.mod_lt _ (by omega)
    have hdiv := Nat.mod_add_div j B.length
    change r + B.length * (j / B.length) = j at hdiv
    change B[r]? = some q at hjq
    have hrec (v : ℕ) (hv : r < v) (hvp : j + (v - r) < p)
        (hvH : v ≤ r + (H + S.length)) (hvB : v < B.length) (hvq : B[v]? = some q) :
        ∃ k, j < k ∧ k ≤ j + (H + S.length) ∧ W[k]? = some q := by
      refine ⟨j + (v - r), by omega, by omega, ?_⟩
      have hshift : j + (v - r) = B.length * (j / B.length) + v := by omega
      rw [get_copies_append hvp, hshift, Nat.mul_add_mod, Nat.mod_eq_of_lt hvB, hvq]
    rcases lt_trichotomy r (B.length - H - 1) with hlt | heq | hgt
    · obtain ⟨v, hv, hvH, hvq⟩ := hB.earlier r hlt hjq
      have hvB := (List.getElem?_eq_some_iff.mp hvq).1
      have hbound : j / B.length < q + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hprod := Nat.mul_le_mul_left B.length (show j / B.length + 1 ≤ q + 1 by omega)
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm B.length (q + 1)] at hprod
      exact hrec v hv (by omega) (by omega) hvB hvq
    · refine ⟨j + (H + 1), by omega, by omega, ?_⟩
      have hmod : (j + (H + 1)) % B.length = 0 := by
        rw [show j + (H + 1) = B.length * (j / B.length) + B.length by omega,
          Nat.mul_add_mod, Nat.mod_self]
      rw [get_copies_append (by omega), hmod, hB.head_eq]
    · exact (hB.tail_ne _ hgt hjq).elim
  · -- `prefix_gap`
    intro r hr0 hr hWr u hu hWu hWno X Z hXne hWX k hk
    have hrp : r < p := by
      by_contra! hge
      exact hW_tail_ne r (by omega) hWr
    -- Bound `r - 1 - u ≤ H`:
    have hL1_le_H : r - 1 - u ≤ H := by
      by_contra! hgt
      have hup : u < p := by omega
      rw [get_copies_append hup] at hWu
      let ur := u % B.length
      have hur : ur < B.length := Nat.mod_lt _ (by omega)
      rcases lt_trichotomy ur (B.length - H - 1) with hlt | heq | hgt'
      · obtain ⟨v, hv, hvH, hvq⟩ := hB.earlier ur hlt hWu
        have hvB := (List.getElem?_eq_some_iff.mp hvq).1
        have hdiv := Nat.mod_add_div u B.length
        have hshift : u + (v - ur) = B.length * (u / B.length) + v := by
          change ur + B.length * (u / B.length) = u at hdiv; omega
        have hvp : u + (v - ur) < p := by
          have hb : u / B.length < q + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hup
          have hprod := Nat.mul_le_mul_left B.length (show u / B.length + 1 ≤ q + 1 by omega)
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm B.length (q + 1)] at hprod
          omega
        exact hWno (u + (v - ur)) (by omega) (by omega)
          (by rw [get_copies_append hvp, hshift, Nat.mul_add_mod, Nat.mod_eq_of_lt hvB, hvq])
      · have hdiv := Nat.mod_add_div u B.length
        change ur + B.length * (u / B.length) = u at hdiv
        have hmod : (u + (H + 1)) % B.length = 0 := by
          rw [show u + (H + 1) = B.length * (u / B.length) + B.length by omega,
            Nat.mul_add_mod, Nat.mod_self]
        exact hWno (u + (H + 1)) (by omega) (by omega)
          (by rw [get_copies_append (by omega), hmod, hB.head_eq])
      · exact hB.tail_ne _ hgt' hWu
    have hXpre : X <+: W := ⟨W.take r ++ Z, by simpa only [List.append_assoc] using hWX.symm⟩
    have hWXat : W[X.length]? = some q := by
      rw [hWX, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_append_left (by simp [hr.le]; omega), List.getElem?_take_of_lt hr0,
        get_copies_append (by omega), Nat.zero_mod, hB.head_eq]
    have hXltp : X.length < p := by
      by_contra! hge
      exact hW_tail_ne X.length (by omega) hWXat
    let a := X.length / B.length
    let c := X.length % B.length
    have hc : c < B.length := Nat.mod_lt _ (by omega)
    have ha : a < q + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hXltp
    have hXdiv : a * B.length + c = X.length := by
      simpa [a, c, Nat.mul_comm a, Nat.add_comm] using Nat.mod_add_div X.length B.length
    by_cases hc0 : c = 0
    · have ha0 : 0 < a := by
        have hXpos := List.length_pos_iff.mpr hXne
        by_contra! ha0'
        have ha0'' : a = 0 := Nat.eq_zero_of_le_zero ha0'
        rw [ha0'', zero_mul, hc0, Nat.add_zero] at hXdiv
        omega
      have haB : B.length ≤ a * B.length := by
        simpa using Nat.mul_le_mul_right B.length (Nat.succ_le_of_lt ha0)
      have hX_eq : X.length = a * B.length := by
        rw [← hXdiv, hc0, Nat.add_zero]
      have hX_lt : X.length - 1 - k < X.length := by
        have := List.length_pos_iff.mpr hXne; omega
      rw [get_of_prefix hXpre hX_lt]
      have hidx : X.length - 1 - k = a * B.length - 1 - k := by omega
      rw [hidx]
      have hW_eq : W = copies a B ++ (copies (q + 1 - a) B ++ S) := by
        dsimp only [W]
        rw [← List.append_assoc, ← copies_add, show a + (q + 1 - a) = q + 1 by omega]
      rw [hW_eq]
      exact copies_tail_get (n := a) hB (by omega) (by omega)
    · have hcpos : 0 < c := by omega
      have hBc : B[c]? = some q := by
        rw [← get_copies_append hXltp]
        exact hWXat
      have hc_le : c ≤ B.length - H - 1 := by
        by_contra! hgt
        exact hB.tail_ne _ hgt hBc
      have hHpos : 0 < H := by
        by_contra! hH0
        have hH0' : H = 0 := by omega
        -- If `H = 0`, `B.length = 1` (since `earlier` at 0 gives `j ≤ 0`), impossible.
        have hB1 : B.length = 1 := by
          by_contra! hne1
          obtain ⟨j, hj, hj0, _⟩ := hB.earlier 0 (by omega) hB.head_eq
          omega
        omega
      -- Show `c + r ≤ B.length`.
      have hcr : c + r ≤ B.length := by
        by_contra! hgt
        by_cases hrB : r ≤ B.length
        · -- `B.drop (B.length - H)` occurs inside `W.take r = B.take r` at `B.length - H - c`.
          have hno : ∀ x, x < H → B[B.length - H - c + x]? ≠ some q := by
            intro x hx
            have h1 : B[B.length - H - c + x]? = (W.take r)[B.length - H - c + x]? := by
              rw [List.getElem?_take_of_lt (by omega), get_copies_append (by omega),
                Nat.mod_eq_of_lt (by omega)]
            have h2 : (W.take r)[B.length - H - c + x]? =
                W[X.length + (B.length - H - c + x)]? := by
              conv_rhs => rw [hWX]
              rw [List.append_assoc, List.getElem?_append_right (by omega),
                Nat.add_sub_cancel_left,
                List.getElem?_append_left (by simp [hr.le]; omega)]
            rw [h1, h2, show X.length + (B.length - H - c + x) =
              (a + 1) * B.length - H + x by rw [Nat.add_mul, one_mul]; omega]
            have hW_eq : W = copies (a + 1) B ++ (copies (q - a) B ++ S) := by
              dsimp only [W]
              rw [show q + 1 = (a + 1) + (q - a) by omega, copies_add, List.append_assoc]
            rw [hW_eq]
            have ha1B : B.length ≤ (a + 1) * B.length := by
              simpa using Nat.mul_le_mul_right B.length (Nat.succ_le_of_lt (Nat.succ_pos a))
            exact copies_tail_get (n := a + 1) hB (by omega) (by omega)
          have := no_early_gap hB hHpos (s := B.length - H - c) (by omega) hno
          omega
        · -- `r > B.length`, so `B` occurs in `W` starting at `X.length = a * B.length + c`.
          by_cases haq : a = q
          · -- Then `B[B.length - H - 1] = q` lands at `(q + 1) * B.length - H - 1 + c > p - H - 1`.
            have hq_land : W[X.length + (B.length - H - 1)]? = some q := by
              have h1 : (W.take r)[B.length - H - 1]? = some q := by
                rw [List.getElem?_take_of_lt (by omega), get_copies_append (by omega),
                  Nat.mod_eq_of_lt (by omega)]
                exact hB.last_eq
              rw [hWX, List.append_assoc, List.getElem?_append_right (by omega),
                Nat.add_sub_cancel_left,
                List.getElem?_append_left (by simp [hr.le]; omega)]
              exact h1
            exact hW_tail_ne (X.length + (B.length - H - 1)) (by
              have : p = (q + 1) * B.length := rfl
              rw [Nat.add_mul, one_mul, ← haq] at this; omega) hq_land
          · -- `a + 1 < q + 1`. The terminal `H` non-`q`s of `B` land in copy `a + 1`.
            by_cases hcH : c ≤ H
            · -- `(a + 1) * B.length` is inside those `H` elements, where `W` has `q`!
              have hq_at : W[(a + 1) * B.length]? = some q := by
                rw [get_copies_append (by
                  have hle := Nat.mul_le_mul_right B.length (show a + 2 ≤ q + 1 by omega)
                  rw [Nat.add_mul] at hle
                  rw [Nat.add_mul, one_mul]
                  omega), Nat.mul_mod_left, hB.head_eq]
              have hno_at : W[(a + 1) * B.length]? ≠ some q := by
                have hidx : (a + 1) * B.length = X.length + (B.length - c) := by
                  rw [Nat.add_mul, one_mul]; omega
                rw [hidx, hWX, List.append_assoc, List.getElem?_append_right (by omega),
                  Nat.add_sub_cancel_left,
                  List.getElem?_append_left (by simp [hr.le]; omega),
                  List.getElem?_take_of_lt (by omega), get_copies_append (by omega),
                  Nat.mod_eq_of_lt (by omega)]
                exact hB.tail_ne _ (by omega)
              exact hno_at hq_at
            · -- `c > H`: `H` non-`q`s sit inside copy `a + 1` of `B` at `[c - H, c)`.
              have hno : ∀ x, x < H → B[c - H + x]? ≠ some q := by
                intro x hx
                have h1 : B[c - H + x]? = W[(a + 1) * B.length + (c - H + x)]? := by
                  rw [get_copies_append (by
                    have hle := Nat.mul_le_mul_right B.length (show a + 2 ≤ q + 1 by omega)
                    rw [show a + 2 = (a + 1) + 1 by omega, Nat.add_mul, one_mul] at hle
                    omega),
                    Nat.mul_comm (a + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                rw [h1, show (a + 1) * B.length + (c - H + x) =
                  X.length + (B.length - H + x) by rw [Nat.add_mul, one_mul]; omega,
                  hWX, List.append_assoc, List.getElem?_append_right (by omega),
                  Nat.add_sub_cancel_left,
                  List.getElem?_append_left (by simp [hr.le]; omega),
                  List.getElem?_take_of_lt (by omega), get_copies_append (by omega),
                  Nat.mod_eq_of_lt (by omega)]
                exact hB.tail_ne _ (by omega)
              have := no_early_gap hB hHpos (s := c - H) (by omega) hno
              omega
      -- Now `c + r ≤ B.length`, so `r < B.length` and `B.take r` sits inside copy `a` of `B`.
      have hrB : r < B.length := by omega
      have hBr : B[r]? = some q := by
        rw [get_copies_append hrp, Nat.mod_eq_of_lt hrB] at hWr
        exact hWr
      have hBu : B[u]? = some q := by
        rw [get_copies_append (by omega), Nat.mod_eq_of_lt (by omega)] at hWu
        exact hWu
      have hBno : ∀ x, u < x → x < r → B[x]? ≠ some q := by
        intro x hux hxr
        have := hWno x hux hxr
        rwa [get_copies_append (by omega), Nat.mod_eq_of_lt (by omega)] at this
      have hB_eq : B = B.take c ++ B.take r ++ B.drop (c + r) := by
        apply List.ext_getElem?
        intro j
        by_cases hj1 : j < c
        · rw [List.append_assoc, List.getElem?_append_left (by simp [hc.le]; omega),
            List.getElem?_take_of_lt hj1]
        · by_cases hj2 : j < c + r
          · rw [List.append_assoc, List.getElem?_append_right (by simp [hc.le]; omega),
              List.length_take, min_eq_left hc.le,
              List.getElem?_append_left (by simp [hrB.le]; omega),
              List.getElem?_take_of_lt (by omega)]
            have h1 : B[j]? = W[a * B.length + j]? := by
              rw [get_copies_append (by
                have := Nat.mul_le_mul_right B.length (show a + 1 ≤ q + 1 by omega)
                rw [Nat.add_mul, one_mul] at this; omega),
                Nat.mul_comm a, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have h2 : W[a * B.length + j]? = (W.take r)[j - c]? := by
              conv_lhs => rw [show a * B.length + j = X.length + (j - c) by omega, hWX]
              rw [List.append_assoc, List.getElem?_append_right (by omega),
                Nat.add_sub_cancel_left,
                List.getElem?_append_left (by simp [hr.le]; omega)]
            rw [h1, h2, List.getElem?_take_of_lt (by omega),
              get_copies_append (by omega), Nat.mod_eq_of_lt (by omega)]
          · rw [List.append_assoc, List.getElem?_append_right (by simp [hc.le]; omega),
              List.length_take, min_eq_left hc.le,
              List.getElem?_append_right (by simp [hrB.le]; omega),
              List.length_take, min_eq_left hrB.le, List.getElem?_drop,
              show c + r + (j - c - r) = j by omega]
      have hpg := hB.prefix_gap r hr0 hrB hBr u hu hBu hBno (B.take c) (B.drop (c + r))
        (by rw [← List.length_pos_iff]; simp [hc.le]; omega) hB_eq
      have hkc : k < c := by
        by_contra! hge
        have := hpg (c - 1) (by omega)
        simp only [List.length_take, min_eq_left hc.le, Nat.sub_self,
          List.getElem?_take_of_lt hcpos] at this
        exact this hB.head_eq
      have hres := hpg k hk
      simp only [List.length_take, min_eq_left hc.le,
        List.getElem?_take_of_lt (by omega : c - 1 - k < c)] at hres
      rw [get_of_prefix hXpre (by omega), get_copies_append (by omega),
        show X.length - 1 - k = B.length * a + (c - 1 - k) by rw [Nat.mul_comm]; omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      exact hres
  · -- `gap_prefix`
    rw [hi]
    intro j hj hjq L hno hnext x hx
    have hjp : j < p := by omega
    rw [get_copies_append hjp] at hjq
    let r := j % B.length
    have hr : r < B.length := Nat.mod_lt _ (by omega)
    have hdiv := Nat.mod_add_div j B.length
    change r + B.length * (j / B.length) = j at hdiv
    have hWdrop : W[W.length - (H + S.length) + x]? = B[B.length - H + x]? := by
      have hidx : W.length - (H + S.length) + x = p - H + x := by omega
      rw [hidx]
      by_cases hxH : x < H
      · rw [get_copies_append (by omega)]
        have : p - H + x = B.length * q + (B.length - H + x) := by
          change (q + 1) * B.length - H + x = _
          rw [Nat.add_mul, one_mul, Nat.mul_comm]; omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      · -- Impossible because `L ≤ H` (since `j < p - H - 1`).
        exfalso
        rcases lt_trichotomy r (B.length - H - 1) with hlt | heq | hgt
        · obtain ⟨v, hv, hvH, hvq⟩ := hB.earlier r hlt hjq
          have hvB := (List.getElem?_eq_some_iff.mp hvq).1
          have hbound : j / B.length < q + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hjp
          have hprod := Nat.mul_le_mul_left B.length (show j / B.length + 1 ≤ q + 1 by omega)
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm B.length (q + 1)] at hprod
          exact hno (v - r) (by omega) (by omega) (by
            rw [get_copies_append (by omega),
              show j + (v - r) = B.length * (j / B.length) + v by omega,
              Nat.mul_add_mod, Nat.mod_eq_of_lt hvB, hvq])
        · exact hno (H + 1) (by omega) (by omega) (by
            rw [get_copies_append (by omega),
              show j + (H + 1) = B.length * (j / B.length) + B.length by omega,
              Nat.mul_add_mod, Nat.mod_self, hB.head_eq])
        · exact hB.tail_ne _ hgt hjq
    rw [hWdrop]
    rcases lt_trichotomy r (B.length - H - 1) with hlt | heq | hgt
    · obtain ⟨v, hv, hvH, hvq⟩ := hB.earlier r hlt hjq
      have hvB := (List.getElem?_eq_some_iff.mp hvq).1
      have hbound : j / B.length < q + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hjp
      have hprod := Nat.mul_le_mul_left B.length (show j / B.length + 1 ≤ q + 1 by omega)
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm B.length (q + 1)] at hprod
      have hLlt : r + L + 1 < B.length := by
        by_contra! hge
        exact hno (v - r) (by omega) (by omega) (by
          rw [get_copies_append (by omega),
            show j + (v - r) = B.length * (j / B.length) + v by omega,
            Nat.mul_add_mod, Nat.mod_eq_of_lt hvB, hvq])
      have hBno' : ∀ y, 1 ≤ y → y ≤ L → B[r + y]? ≠ some q := by
        intro y hy1 hyL
        have := hno y hy1 hyL
        rwa [get_copies_append (by omega),
          show j + y = B.length * (j / B.length) + (r + y) by omega,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at this
      have hBnext : B[r + L + 1]? = some q := by
        rwa [get_copies_append (by omega),
          show j + L + 1 = B.length * (j / B.length) + (r + L + 1) by omega,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hLlt] at hnext
      rw [get_copies_append (by omega),
        show j + 1 + x = B.length * (j / B.length) + (r + 1 + x) by omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      exact hB.gap_prefix r hlt hjq L hBno' hBnext x hx
    · have hLH : L ≤ H := by
        by_contra! hgt
        exact hno (H + 1) (by omega) (by omega) (by
          rw [get_copies_append (by omega),
            show j + (H + 1) = B.length * (j / B.length) + B.length by omega,
            Nat.mul_add_mod, Nat.mod_self, hB.head_eq])
      rw [get_copies_append (by omega),
        show j + 1 + x = B.length * (j / B.length) + (B.length - H + x) by omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · exact (hB.tail_ne _ hgt hjq).elim

private structure Stage (q n : ℕ) where
  block : List ℕ
  gap : ℕ
  glue : List ℕ
  good : Block q block gap
  glue_avoids : q ∉ glue
  current : copies (q + 1) block ++ glue =
    gijswijtPrefix q ((copies (q + 1) block ++ glue).length)
  higher : block.drop (block.length - gap) ++ glue = gijswijtPrefix (q + 1) n

private theorem stage_advance {q n : ℕ} (hq : 1 ≤ q) (A : Stage q n)
    (h : q < max q (curlingNumber (copies (q + 1) A.block ++ A.glue))) :
    Nonempty (Stage q (n + 1)) := by
  let W := copies (q + 1) A.block ++ A.glue
  let x := max q (curlingNumber W)
  have hnext : x = max (q + 1) (curlingNumber (gijswijtPrefix (q + 1) n)) := by
    rw [← A.higher]
    by_cases hglue : A.glue = []
    · have hW : curlingNumber W = q + 1 := by
        simpa [W, hglue] using copies_next hq A.good
      have hT : curlingNumber (A.block.drop (A.block.length - A.gap) ++ A.glue) ≤ q := by
        rw [hglue, List.append_nil]
        exact (curlingNumber_le_of_suffix (List.drop_suffix _ _)).trans A.good.curling_le
      dsimp only [x]
      omega
    · have hcurl := glue_curling hq A.good A.glue_avoids hglue
      change x = _ at hcurl
      change q < x at h
      omega
  refine ⟨⟨A.block, A.gap, A.glue ++ [x], A.good, ?_, ?_, ?_⟩⟩
  · change q < x at h
    simp [A.glue_avoids, ne_of_lt h]
  · rw [← List.append_assoc]
    change W ++ [x] = gijswijtPrefix q (W ++ [x]).length
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, gijswijtPrefix]
    change W ++ [max q (curlingNumber W)] =
      gijswijtPrefix q W.length ++ [max q (curlingNumber (gijswijtPrefix q W.length))]
    exact congrArg (fun P => P ++ [max q (curlingNumber P)]) A.current
  · rw [← List.append_assoc, A.higher, hnext, gijswijtPrefix]

private theorem stages {q : ℕ} (hq : 1 ≤ q) (n : ℕ) : Nonempty (Stage q n) := by
  induction n with
  | zero =>
    let B := gijswijtBlock q 1
    have hB := block_one hq
    refine ⟨⟨B, 0, [], hB, by simp, ?_, by simp [gijswijtPrefix]⟩⟩
    simpa only [List.append_nil, copies_length] using copies_prefix_eq hq hB
  | succ n ih =>
    obtain ⟨A⟩ := ih
    let W := copies (q + 1) A.block ++ A.glue
    by_cases hc : curlingNumber W ≤ q
    · have hne : A.glue ≠ [] := by
        intro he
        have h := copies_next hq A.good
        simp [W, he, h] at hc
      have hB := block_extend A.good A.glue_avoids hne A.current hc
      let H := A.gap + A.glue.length
      have hg := A.good.gap_lt
      have hdrop : W.drop (W.length - H) = gijswijtPrefix (q + 1) n := by
        have he : W.length - H = (q + 1) * A.block.length - A.gap := by
          simp only [W, H, List.length_append, copies_length, Nat.add_sub_add_right]
        rw [he, drop_copies_tail (by omega) hg, A.higher]
      let A' : Stage q n := ⟨W, H, [], hB, by simp,
        by simpa only [List.append_nil, copies_length] using copies_prefix_eq hq hB,
        by simpa only [List.append_nil] using hdrop⟩
      apply stage_advance hq A'
      have h := copies_next hq hB
      change q < max q (curlingNumber (copies (q + 1) W ++ []))
      change curlingNumber (copies (q + 1) W) = q + 1 at h
      simp [h]
    · apply stage_advance hq A
      change q < max q (curlingNumber W)
      omega

private theorem stage_suffix {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    ∃ l, gijswijtPrefix (q + 1) n <:+ gijswijtPrefix q l := by
  obtain ⟨A⟩ := stages hq n
  let W := copies (q + 1) A.block ++ A.glue
  refine ⟨W.length, ?_⟩
  have hd := drop_copies_tail (S := A.glue) (by omega : 0 < q + 1) A.good.gap_lt
  rw [← A.current, ← A.higher, ← hd]
  exact List.drop_suffix _ _

private theorem exists_large_term (d : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    ∃ l, q + d ∈ gijswijtPrefix q l := by
  induction d generalizing q with
  | zero =>
    refine ⟨1, ?_⟩
    simp [gijswijtPrefix, curlingNumber_nil, hq]
  | succ d ih =>
    obtain ⟨n, hn⟩ := ih (q := q + 1) (by omega)
    obtain ⟨l, hl⟩ := stage_suffix hq n
    exact ⟨l, hl.subset (by simpa only [Nat.add_right_comm q 1 d, Nat.add_assoc] using hn)⟩

private theorem order_after_first {q n x : ℕ} (hq : 1 ≤ q)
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

private theorem exists_return {q : ℕ} (hq : 1 ≤ q) (p : ℕ) :
    ∃ l, p < l ∧ gijswijtTerm q (l + 1) = q := by
  let x := q + (gijswijtPrefix q p).sum + 1
  have hx : ∃ l, x ∈ gijswijtPrefix q l := by
    simpa only [x, Nat.add_assoc] using exists_large_term ((gijswijtPrefix q p).sum + 1) hq
  classical
  let l := Nat.find hx
  have hl : x ∈ gijswijtPrefix q l := Nat.find_spec hx
  have hp : p < l := by
    by_contra! h
    have hxmem := (prefix_mono q h).subset hl
    obtain ⟨L, R, he⟩ := List.append_of_mem hxmem
    have hsum : x ≤ (gijswijtPrefix q p).sum := by rw [he, List.sum_append]; simp; omega
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  have hprev : x ∉ gijswijtPrefix q n := fun h => by
    have hh : l ≤ n := Nat.find_min' hx h
    omega
  exact ⟨l, hp, by rw [hn]; exact order_after_first hq hprev (by rwa [hn] at hl)⟩

private theorem block_step {q u H : ℕ} (hq : 1 ≤ q) (hu : 1 ≤ u)
    (hB : Block q (gijswijtBlock q u) H) :
    q ∉ gijswijtGlue q u ∧ gijswijtGlue q u ≠ [] ∧
      gijswijtBlock q (u + 1) =
        copies (q + 1) (gijswijtBlock q u) ++ gijswijtGlue q u ∧
      Block q (gijswijtBlock q (u + 1)) (H + (gijswijtGlue q u).length) := by
  let B := gijswijtBlock q u
  let b := gijswijtBlockLength q u
  let p := (q + 1) * b
  let l := gijswijtBlockLength q (u + 1)
  let S := gijswijtGlue q u
  have hb : B.length = b := prefix_length _ _
  have hrec : l = sInf {k | p < k ∧ gijswijtTerm q (k + 1) = q} := by
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
    rfl
  have hnon : {k | p < k ∧ gijswijtTerm q (k + 1) = q}.Nonempty := exists_return hq p
  have hl : p < l ∧ gijswijtTerm q (l + 1) = q := hrec.symm ▸ Nat.sInf_mem hnon
  have hcopy : copies (q + 1) B = gijswijtPrefix q p := by
    change copies (q + 1) B = gijswijtPrefix q ((q + 1) * b)
    rw [← hb]
    exact copies_prefix_eq hq hB
  have heq : gijswijtBlock q (u + 1) = copies (q + 1) B ++ S := by
    change gijswijtPrefix q l = copies (q + 1) B ++ (gijswijtPrefix q l).drop p
    rw [hcopy, ← prefix_take q hl.1.le]
    exact (List.take_append_drop _ _).symm
  have hs : q ∉ S := by
    intro hm
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
    change ((gijswijtPrefix q l).drop p)[j]? = some q at hj
    rw [List.getElem?_drop] at hj
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    rw [prefix_length] at hjl
    rw [prefix_get q hjl] at hj
    have hc : max q (curlingNumber (gijswijtPrefix q (p + j))) = q := Option.some.inj hj
    have ht : gijswijtTerm q (p + j + 1) = q := next_eq_order.mpr (by omega)
    by_cases hj0 : j = 0
    · rw [hj0, Nat.add_zero, ← hcopy, copies_next hq hB] at hc
      omega
    · have hm' : p + j ∈ {k | p < k ∧ gijswijtTerm q (k + 1) = q} := ⟨by omega, ht⟩
      have hle : l ≤ p + j := hrec.symm ▸ Nat.sInf_le hm'
      omega
  have hne : S ≠ [] := by
    rw [← List.length_pos_iff, show S.length = l - p by
      simp [S, gijswijtGlue, gijswijtBlock, prefix_length, l, p, b]]
    omega
  refine ⟨hs, hne, heq, ?_⟩
  have hlen : (gijswijtBlock q (u + 1)).length = l := prefix_length _ _
  have hW : gijswijtBlock q (u + 1) =
      gijswijtPrefix q (gijswijtBlock q (u + 1)).length := by rw [hlen]; rfl
  have hc : curlingNumber (gijswijtBlock q (u + 1)) ≤ q := next_eq_order.mp hl.2
  rw [heq] at hW hc ⊢
  exact block_extend hB hs hne hW hc

private theorem glueConcat_succ (q t : ℕ) (ht : 1 ≤ t) :
    gijswijtGlueConcat q (t + 1) = gijswijtGlueConcat q t ++ gijswijtGlue q t := by
  unfold gijswijtGlueConcat
  rw [Nat.add_sub_cancel, show t = (t - 1) + 1 by omega, List.range_succ, List.map_append,
    List.flatten_append]
  simp [show t - 1 + 1 = t by omega]

/-- Simultaneous invariant for `gijswijtBlock q t` and `gijswijtGlueConcat q t` (`q ≥ 1, t ≥ 1`). -/
private theorem block_and_glue {q t : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t) :
    Block q (gijswijtBlock q t) (gijswijtGlueConcat q t).length ∧
      (gijswijtBlock q t).drop
          ((gijswijtBlock q t).length - (gijswijtGlueConcat q t).length) =
        gijswijtGlueConcat q t ∧
      q ∉ gijswijtGlueConcat q t ∧
      gijswijtGlueConcat q t = gijswijtPrefix (q + 1) (gijswijtGlueConcat q t).length := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [gijswijtGlueConcat_one] using block_one hq
    · simp [gijswijtGlueConcat_one, gijswijtBlock_one hq]
    · simp [gijswijtGlueConcat_one]
    · simp [gijswijtGlueConcat_one, gijswijtPrefix]
  | succ n ih =>
    obtain ⟨hB, hdrop, hnotmem, hpref⟩ := ih (by omega)
    obtain ⟨hS, hSne, hEq, hB'⟩ := block_step hq (by omega : 1 ≤ n + 1) hB
    have hgc : gijswijtGlueConcat q (n + 1 + 1) =
        gijswijtGlueConcat q (n + 1) ++ gijswijtGlue q (n + 1) :=
      glueConcat_succ q (n + 1) (by omega)
    have hlen_gc : (gijswijtGlueConcat q (n + 1 + 1)).length =
        (gijswijtGlueConcat q (n + 1)).length + (gijswijtGlue q (n + 1)).length := by
      rw [hgc, List.length_append]
    refine ⟨hlen_gc ▸ hB', ?_, ?_, ?_⟩
    · rw [hEq, hlen_gc, List.length_append, copies_length, Nat.add_sub_add_right,
        drop_copies_tail (by omega) hB.gap_lt, hdrop, hgc]
    · rw [hgc, List.mem_append]; push Not; exact ⟨hnotmem, hS⟩
    · -- Show `T_{n+2} = gijswijtPrefix (q + 1) |T_{n+2}|` by induction on prefixes of `S_{n+1}`.
      rw [hgc]
      suffices ∀ k ≤ (gijswijtGlue q (n + 1)).length,
          gijswijtGlueConcat q (n + 1) ++ (gijswijtGlue q (n + 1)).take k =
            gijswijtPrefix (q + 1) ((gijswijtGlueConcat q (n + 1)).length + k) by
        simpa only [List.take_length, List.length_append] using
          this (gijswijtGlue q (n + 1)).length le_rfl
      intro k hk
      induction k with
      | zero => simpa using hpref
      | succ k ihk =>
        rw [List.take_add_one, ← List.append_assoc, ihk (by omega), ← Nat.add_assoc,
          gijswijtPrefix]
        have hpos : (q + 1) * (gijswijtBlock q (n + 1)).length + k <
            (gijswijtBlock q (n + 1 + 1)).length := by
          rw [hEq, List.length_append, copies_length]; omega
        have hgetS : (gijswijtGlue q (n + 1))[k]? =
            (gijswijtBlock q (n + 1 + 1))[(q + 1) * (gijswijtBlock q (n + 1)).length + k]? := by
          rw [hEq, List.getElem?_append_right (by rw [copies_length]; omega), copies_length,
            Nat.add_sub_cancel_left]
        have hgetW :
            (gijswijtBlock q (n + 1 + 1))[(q + 1) * (gijswijtBlock q (n + 1)).length + k]? =
              some (max q (curlingNumber
                (copies (q + 1) (gijswijtBlock q (n + 1)) ++
                  (gijswijtGlue q (n + 1)).take k))) := by
          have hprefW : copies (q + 1) (gijswijtBlock q (n + 1)) ++
              (gijswijtGlue q (n + 1)).take k =
              gijswijtPrefix q ((q + 1) * (gijswijtBlock q (n + 1)).length + k) := by
            have hpre : copies (q + 1) (gijswijtBlock q (n + 1)) ++
                (gijswijtGlue q (n + 1)).take k <+: gijswijtBlock q (n + 1 + 1) := by
              rw [hEq]
              obtain ⟨T, hT⟩ := List.take_prefix k (gijswijtGlue q (n + 1))
              exact ⟨T, by rw [List.append_assoc, hT]⟩
            have hlen' : (copies (q + 1) (gijswijtBlock q (n + 1)) ++
                (gijswijtGlue q (n + 1)).take k).length =
                (q + 1) * (gijswijtBlock q (n + 1)).length + k := by
              simp [copies_length, show k ≤ (gijswijtGlue q (n + 1)).length by omega]
            rw [← hlen']
            exact eq_prefix (hB'.prefix_eq ▸ hpre)
          rw [hB'.prefix_eq, prefix_get q hpos, ← hprefW]
        have hval : max q (curlingNumber
              (copies (q + 1) (gijswijtBlock q (n + 1)) ++
                (gijswijtGlue q (n + 1)).take k)) =
            max (q + 1) (curlingNumber
              (gijswijtPrefix (q + 1) ((gijswijtGlueConcat q (n + 1)).length + k))) := by
          rw [← ihk (by omega)]
          have hne_q : max q (curlingNumber
              (copies (q + 1) (gijswijtBlock q (n + 1)) ++
                (gijswijtGlue q (n + 1)).take k)) ≠ q := by
            intro hqeq
            have hmem : q ∈ gijswijtGlue q (n + 1) :=
              List.mem_of_getElem? (hgetS.trans (hgetW.trans (by rw [hqeq])))
            exact hS hmem
          by_cases hk0 : k = 0
          · subst hk0
            have hc := copies_next hq hB
            have hT : curlingNumber (gijswijtGlueConcat q (n + 1)) ≤ q := by
              rw [← hdrop]
              exact (curlingNumber_le_of_suffix (List.drop_suffix _ _)).trans hB.curling_le
            simp only [List.take_zero, List.append_nil, hc]
            omega
          · have htake_ne : (gijswijtGlue q (n + 1)).take k ≠ [] :=
              List.length_pos_iff.mp (by simp; omega)
            have htake_not : q ∉ (gijswijtGlue q (n + 1)).take k :=
              fun hm => hS (List.mem_of_mem_take hm)
            have hgc' := glue_curling hq hB htake_not htake_ne
            rw [hdrop] at hgc'
            omega
        rw [hgetS, hgetW, hval]
        rfl

private theorem blockLength_succ {q t : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t) :
    gijswijtBlockLength q (t + 1) =
      (q + 1) * gijswijtBlockLength q t + (gijswijtGlue q t).length := by
  obtain ⟨hB, _, _, _⟩ := block_and_glue hq ht
  obtain ⟨_, _, hEq, _⟩ := block_step hq ht hB
  have := congrArg List.length hEq
  simpa [gijswijtBlock, prefix_length, copies_length] using this

private theorem glue_length_pos {q t : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t) :
    0 < (gijswijtGlue q t).length := by
  obtain ⟨hB, _, _, _⟩ := block_and_glue hq ht
  obtain ⟨_, hne, _, _⟩ := block_step hq ht hB
  exact List.length_pos_iff.mpr hne

private theorem blockLength_strictMono {q : ℕ} (hq : 1 ≤ q) {t₁ t₂ : ℕ}
    (h1 : 1 ≤ t₁) (h : t₁ < t₂) :
    gijswijtBlockLength q t₁ < gijswijtBlockLength q t₂ := by
  induction t₂ with
  | zero => omega
  | succ m ih =>
    by_cases heq : t₁ = m
    · subst heq
      rw [blockLength_succ hq h1]
      have hpos := glue_length_pos hq h1
      have : gijswijtBlockLength q t₁ ≤ (q + 1) * gijswijtBlockLength q t₁ :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    · have hm : 1 ≤ m := by omega
      have hlt : t₁ < m := by omega
      have hih := ih hlt
      rw [blockLength_succ hq hm]
      have hpos := glue_length_pos hq hm
      have : gijswijtBlockLength q m ≤ (q + 1) * gijswijtBlockLength q m :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega

private theorem glueConcat_length_strictMono {q : ℕ} (hq : 1 ≤ q) {t₁ t₂ : ℕ}
    (h1 : 1 ≤ t₁) (h : t₁ < t₂) :
    (gijswijtGlueConcat q t₁).length < (gijswijtGlueConcat q t₂).length := by
  induction t₂ with
  | zero => omega
  | succ m ih =>
    by_cases heq : t₁ = m
    · subst heq
      rw [glueConcat_succ q t₁ h1, List.length_append]
      have := glue_length_pos hq h1
      omega
    · have hm : 1 ≤ m := by omega
      have hih := ih (by omega)
      rw [glueConcat_succ q m hm, List.length_append]
      have := glue_length_pos hq hm
      omega

private theorem glueConcat_length_mono {q : ℕ} (hq : 1 ≤ q) {t₁ t₂ : ℕ}
    (h1 : 1 ≤ t₁) (h : t₁ ≤ t₂) :
    (gijswijtGlueConcat q t₁).length ≤ (gijswijtGlueConcat q t₂).length := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact (glueConcat_length_strictMono hq h1 hlt).le

end MetaMathlibExt.GijswijtComplete

namespace MetaMathlibExt

open GijswijtComplete

/-- **Concatenated glue strings occur in a block only at its end.** Let $m \ge 1$ and $t \ge 2$.
The element $m$ followed by the concatenated glue string $T^{(m)}_t$ is a suffix of the block
$B^{(m)}_t$, and whenever $B^{(m)}_t = X\,T^{(m)}_t\,Y$ for strings $X$ and $Y$, the string $Y$ is
empty; that is, $T^{(m)}_t$ occurs in $B^{(m)}_t$ only as a suffix.

Source: Levi van de Pol, *The Growth Rate of Gijswijt's Sequence*, Journal of Integer Sequences
28 (2025), Article 25.4.6, Lemma 4 (`jis-2025-25.4.6-lem-4`). -/
public theorem gijswijtGlueConcat_suffix_block {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) :
    m :: gijswijtGlueConcat m t <:+ gijswijtBlock m t ∧
      ∀ X Y : List ℕ, gijswijtBlock m t = X ++ gijswijtGlueConcat m t ++ Y → Y = [] := by
  obtain ⟨hB, hdrop, hnotmem, _⟩ := block_and_glue hm (by omega : 1 ≤ t)
  have hHpos : 0 < (gijswijtGlueConcat m t).length := by
    have := glueConcat_length_strictMono hm (by omega : 1 ≤ 1) (by omega : 1 < t)
    simpa [gijswijtGlueConcat_one] using this
  have hgap := hB.gap_lt
  constructor
  · have hdrop1 :
        (gijswijtBlock m t).drop
            ((gijswijtBlock m t).length - (gijswijtGlueConcat m t).length - 1) =
          m :: gijswijtGlueConcat m t := by
      have hidx : (gijswijtBlock m t).length - (gijswijtGlueConcat m t).length - 1 <
          (gijswijtBlock m t).length := by omega
      rw [← List.cons_getElem_drop_succ (h := hidx)]
      have hget : (gijswijtBlock m t)[
          (gijswijtBlock m t).length - (gijswijtGlueConcat m t).length - 1] = m := by
        have := hB.last_eq
        rw [List.getElem?_eq_getElem hidx] at this
        exact Option.some.inj this
      rw [hget, show (gijswijtBlock m t).length - (gijswijtGlueConcat m t).length - 1 + 1 =
        (gijswijtBlock m t).length - (gijswijtGlueConcat m t).length by omega, hdrop]
    rw [← hdrop1]
    exact List.drop_suffix _ _
  · intro X Y hXY
    have hlen := congrArg List.length hXY
    simp only [List.length_append] at hlen
    have hno : ∀ x, x < (gijswijtGlueConcat m t).length →
        (gijswijtBlock m t)[X.length + x]? ≠ some m := by
      intro x hx hq
      rw [hXY, List.append_assoc, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, List.getElem?_append_left hx] at hq
      exact hnotmem (List.mem_of_getElem? hq)
    have hX := no_early_gap hB hHpos (s := X.length) (by omega) hno
    exact List.length_eq_zero_iff.mp (by omega)

/-- **Concatenated glue strings are the next-order prefixes with small curling number.** Let
$m \ge 1$. A finite string $P$ of natural numbers is a prefix of the $(m+1)$th order Gijswijt
sequence $A^{(m+1)}$ with curling number $\mathcal{C}(P) \le m$ if and only if $P = T^{(m)}_t$ for
some $t \ge 1$, where $T^{(m)}_t$ is the concatenated glue string.

Source: Levi van de Pol, *The Growth Rate of Gijswijt's Sequence*, Journal of Integer Sequences
28 (2025), Article 25.4.6, Lemma 5 (`jis-2025-25.4.6-lem-5`). -/
public theorem gijswijtGlueConcat_iff_prefix {m : ℕ} (hm : 1 ≤ m) (P : List ℕ) :
    (P = gijswijtPrefix (m + 1) P.length ∧ curlingNumber P ≤ m) ↔
      ∃ t, 1 ≤ t ∧ P = gijswijtGlueConcat m t := by
  constructor
  · rintro ⟨hP, hcurl⟩
    -- Since `|T_t|` is strictly increasing, find the least `t ≥ 1` with `P.length ≤ |T_t|`.
    have hex : ∃ t, 1 ≤ t ∧ P.length ≤ (gijswijtGlueConcat m t).length := by
      refine ⟨P.length + 1, by omega, ?_⟩
      induction P.length with
      | zero => simp
      | succ n ih =>
        have := glueConcat_length_strictMono hm (by omega : 1 ≤ n + 1)
          (by omega : n + 1 < n + 1 + 1)
        omega
    classical
    let t := Nat.find hex
    have ht : 1 ≤ t ∧ P.length ≤ (gijswijtGlueConcat m t).length := Nat.find_spec hex
    by_cases heq : P.length = (gijswijtGlueConcat m t).length
    · refine ⟨t, ht.1, ?_⟩
      obtain ⟨_, _, _, hTpref⟩ := block_and_glue hm ht.1
      rw [hP, heq, ← hTpref]
    · -- Otherwise `|T_{t-1}| < P.length < |T_t|`, contradicting minimality of `β(t)`.
      exfalso
      have ht2 : 2 ≤ t := by
        by_contra! hlt
        have ht1 : t = 1 := by omega
        have ht' : P.length ≤ (gijswijtGlueConcat m 1).length := by simpa [ht1] using ht.2
        have heq' : P.length ≠ (gijswijtGlueConcat m 1).length := by simpa [ht1] using heq
        rw [gijswijtGlueConcat_one, List.length_nil] at ht' heq'
        omega
      let u := t - 1
      have hu1 : 1 ≤ u := by omega
      have htu : t = u + 1 := by omega
      have hult : (gijswijtGlueConcat m u).length < P.length := by
        by_contra! hle
        have := Nat.find_min' hex ⟨hu1, hle⟩
        omega
      obtain ⟨hBu, hdropu, _, hprefu⟩ := block_and_glue hm hu1
      obtain ⟨hSu, _, hEqu, _⟩ := block_step hm hu1 hBu
      let k := P.length - (gijswijtGlueConcat m u).length
      have hkpos : 0 < k := by omega
      have hklt : k < (gijswijtGlue m u).length := by
        have hlen_t : (gijswijtGlueConcat m t).length =
            (gijswijtGlueConcat m u).length + (gijswijtGlue m u).length := by
          rw [htu, glueConcat_succ m u hu1, List.length_append]
        omega
      let S' := (gijswijtGlue m u).take k
      have hS'ne : S' ≠ [] := List.length_pos_iff.mp (by simp [S']; omega)
      have hS'not : m ∉ S' := fun hm' => hSu (List.mem_of_mem_take hm')
      have hTS' : gijswijtGlueConcat m u ++ S' = P := by
        obtain ⟨_, _, _, hpreft⟩ := block_and_glue hm ht.1
        have hTpre : gijswijtGlueConcat m u ++ S' <+: gijswijtGlueConcat m t := by
          rw [htu, glueConcat_succ m u hu1]
          obtain ⟨T, hT⟩ := List.take_prefix k (gijswijtGlue m u)
          exact ⟨T, by rw [List.append_assoc, hT]⟩
        have hlen' : (gijswijtGlueConcat m u ++ S').length = P.length := by
          simp [S', show k ≤ (gijswijtGlue m u).length by omega]; omega
        rw [hP, ← hlen']
        exact eq_prefix (hpreft ▸ hTpre)
      -- `copies (m + 1) B_u ++ S'` is a prefix of `B_t` of length `(m + 1) β(u) + k < β(t)`
      -- whose curling number is `≤ m`, contradicting `β(t) = sInf ...`.
      let p := (m + 1) * gijswijtBlockLength m u
      have hWpre : copies (m + 1) (gijswijtBlock m u) ++ S' <+: gijswijtBlock m t := by
        rw [htu, hEqu]
        obtain ⟨T, hT⟩ := List.take_prefix k (gijswijtGlue m u)
        exact ⟨T, by rw [List.append_assoc, hT]⟩
      have hWlen : (copies (m + 1) (gijswijtBlock m u) ++ S').length = p + k := by
        simp [copies_length, gijswijtBlock, prefix_length, S', p,
          show k ≤ (gijswijtGlue m u).length by omega]
      have hWeq : copies (m + 1) (gijswijtBlock m u) ++ S' = gijswijtPrefix m (p + k) := by
        rw [← hWlen]
        exact eq_prefix hWpre
      have hgc := glue_curling hm hBu hS'not hS'ne
      rw [hdropu, hTS', hWeq] at hgc
      have hterm : gijswijtTerm m (p + k + 1) = m := next_eq_order.mpr (by omega)
      have hrec : gijswijtBlockLength m t =
          sInf {l | p < l ∧ gijswijtTerm m (l + 1) = m} := by
        obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
        dsimp only [p]
        rw [htu, hv]; rfl
      have hle : gijswijtBlockLength m t ≤ p + k :=
        hrec.symm ▸ Nat.sInf_le ⟨by omega, hterm⟩
      have hblt := blockLength_succ hm hu1
      rw [← htu] at hblt
      change gijswijtBlockLength m t = p + (gijswijtGlue m u).length at hblt
      omega
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨hB, hdrop, _, hpref⟩ := block_and_glue hm ht
    refine ⟨hpref, ?_⟩
    rw [← hdrop]
    exact (curlingNumber_le_of_suffix (List.drop_suffix _ _)).trans hB.curling_le

/-- **Runs of the smallest term in a block.** Let $m \ge 1$ and $t \ge 2$, and consider the block
$B_t^{(m)}$ of the $m$th order Gijswijt sequence. Every maximal run of consecutive terms equal to
$m$ in $B_t^{(m)}$ has length exactly $m + 1$, and the term right after the run exists and equals
$m + 1$.

Source: Levi van de Pol, *The Growth Rate of Gijswijt's Sequence*, Journal of Integer Sequences
28 (2025), Article 25.4.6, Lemma 6 (`jis-2025-25.4.6-lem-6`). -/
public theorem gijswijtBlock_runs {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) (j r : ℕ)
    (hr : 0 < r) (hrun : ∀ i, j ≤ i → i < j + r → (gijswijtBlock m t)[i]? = some m)
    (hleft : j = 0 ∨ (gijswijtBlock m t)[j - 1]? ≠ some m)
    (hright : (gijswijtBlock m t)[j + r]? ≠ some m) :
    r = m + 1 ∧ (gijswijtBlock m t)[j + r]? = some (m + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 2 := ⟨t - 2, by omega⟩
  induction n generalizing j r with
  | zero =>
    obtain ⟨hB1, _, _, _⟩ := block_and_glue hm (by decide : 1 ≤ 1)
    obtain ⟨hS1, hS1ne, hEq, hB2⟩ := block_step hm (by decide : 1 ≤ 1) hB1
    change _ ∧ (gijswijtBlock m (1 + 1))[j + r]? = _
    have hcopies : copies (m + 1) (gijswijtBlock m 1) = List.replicate (m + 1) m := by
      rw [gijswijtBlock_one hm]
      clear hB1 hS1 hS1ne hEq hB2 hrun hleft hright
      induction m + 1 with
      | zero => rfl
      | succ k ih => rw [copies_succ, ih, List.replicate_succ]; rfl
    have hEq' : gijswijtBlock m (1 + 1) = List.replicate (m + 1) m ++ gijswijtGlue m 1 := by
      rwa [hcopies] at hEq
    have hjlt : j < m + 1 := by
      have hjq := hrun j le_rfl (by omega)
      rw [hEq'] at hjq
      by_contra! hge
      rw [List.getElem?_append_right (by simp; omega)] at hjq
      exact hS1 (List.mem_of_getElem? hjq)
    have hj0 : j = 0 := by
      rcases hleft with h0 | hne
      · exact h0
      · exfalso; apply hne
        rw [hEq', List.getElem?_append_left (by simp; omega),
          List.getElem?_replicate]
        simp [show j - 1 < m + 1 by omega]
    subst hj0
    have hrm : r = m + 1 := by
      apply le_antisymm
      · by_contra! hgt
        have hq := hrun (m + 1) (by omega) (by omega)
        rw [hEq', List.getElem?_append_right (by simp)] at hq
        exact hS1 (List.mem_of_getElem? hq)
      · by_contra! hlt
        apply hright
        rw [Nat.zero_add, hEq', List.getElem?_append_left (by simp; omega),
          List.getElem?_replicate]
        simp [hlt]
    refine ⟨hrm, ?_⟩
    rw [Nat.zero_add, hrm]
    have hpos : m + 1 < (gijswijtBlock m (1 + 1)).length := by
      rw [hEq', List.length_append, List.length_replicate]
      have := List.length_pos_iff.mpr hS1ne; omega
    rw [hB2.prefix_eq, prefix_get m hpos]
    have hpre : gijswijtPrefix m (m + 1) = copies (m + 1) (gijswijtBlock m 1) := by
      have := copies_prefix_eq hm hB1
      simpa [gijswijtBlock_one hm] using this.symm
    rw [hpre, copies_next hm hB1, max_eq_right (by omega)]
  | succ n ih =>
    have hu : 2 ≤ n + 2 := by omega
    obtain ⟨hB, _, _, _⟩ := block_and_glue hm (by omega : 1 ≤ n + 2)
    obtain ⟨hS, _, hEq, _⟩ := block_step hm (by omega : 1 ≤ n + 2) hB
    let B := gijswijtBlock m (n + 2)
    have hBpos : 0 < B.length := Nat.zero_lt_of_lt hB.gap_lt
    have hBend : B[B.length - 1]? ≠ some m := by
      have hHpos : 0 < (gijswijtGlueConcat m (n + 2)).length := by
        have := glueConcat_length_strictMono hm (by decide : 1 ≤ 1) (by omega : 1 < n + 2)
        simpa [gijswijtGlueConcat_one] using this
      have hgap := hB.gap_lt
      exact hB.tail_ne (B.length - 1) (by dsimp only [B]; omega)
    have hW : gijswijtBlock m (n + 1 + 2) = copies (m + 1) B ++ gijswijtGlue m (n + 2) := by
      simpa [show n + 1 + 2 = (n + 2) + 1 by omega] using hEq
    have hjlt : j < (m + 1) * B.length := by
      have hjq := hrun j le_rfl (by omega)
      rw [hW] at hjq
      by_contra! hge
      rw [List.getElem?_append_right (by rwa [copies_length])] at hjq
      exact hS (List.mem_of_getElem? hjq)
    let a := j / B.length
    let j' := j % B.length
    have ha : a < m + 1 := (Nat.div_lt_iff_lt_mul hBpos).mpr hjlt
    have hj' : j' < B.length := Nat.mod_lt j hBpos
    have hdiv : a * B.length + j' = j := by
      simpa [a, j', Nat.mul_comm a, Nat.add_comm] using Nat.mod_add_div j B.length
    have hj'r : j' + r < B.length := by
      by_contra! hge
      have hq := hrun (a * B.length + (B.length - 1)) (by omega) (by omega)
      rw [hW, get_copies_append (by
        have := Nat.mul_le_mul_right B.length (show a + 1 ≤ m + 1 by omega)
        rw [Nat.add_mul, one_mul] at this; omega),
        Nat.mul_comm a, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hq
      exact hBend hq
    have hrun' : ∀ i, j' ≤ i → i < j' + r → B[i]? = some m := by
      intro i hi1 hi2
      have hq := hrun (a * B.length + i) (by omega) (by omega)
      rw [hW, get_copies_append (by
        have := Nat.mul_le_mul_right B.length (show a + 1 ≤ m + 1 by omega)
        rw [Nat.add_mul, one_mul] at this; omega),
        Nat.mul_comm a, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hq
      exact hq
    have hleft' : j' = 0 ∨ B[j' - 1]? ≠ some m := by
      by_cases h0 : j' = 0
      · exact Or.inl h0
      · right
        have hj0 : j ≠ 0 := by omega
        have hne := hleft.resolve_left hj0
        rw [hW, show j - 1 = a * B.length + (j' - 1) by omega,
          get_copies_append (by
            have := Nat.mul_le_mul_right B.length (show a + 1 ≤ m + 1 by omega)
            rw [Nat.add_mul, one_mul] at this; omega),
          Nat.mul_comm a, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hne
        exact hne
    have hright' : B[j' + r]? ≠ some m := by
      have hne := hright
      rw [hW, show j + r = a * B.length + (j' + r) by omega,
        get_copies_append (by
          have := Nat.mul_le_mul_right B.length (show a + 1 ≤ m + 1 by omega)
          rw [Nat.add_mul, one_mul] at this; omega),
        Nat.mul_comm a, Nat.mul_add_mod, Nat.mod_eq_of_lt hj'r] at hne
      exact hne
    obtain ⟨hrm, hnext⟩ := ih j' r hr hu hrun' hleft' hright'
    refine ⟨hrm, ?_⟩
    rw [hW, show j + r = a * B.length + (j' + r) by omega,
      get_copies_append (by
        have := Nat.mul_le_mul_right B.length (show a + 1 ≤ m + 1 by omega)
        rw [Nat.add_mul, one_mul] at this; omega),
      Nat.mul_comm a, Nat.mul_add_mod, Nat.mod_eq_of_lt hj'r]
    exact hnext

/-- **First occurrences end blocks.** Let $1 \le m \le n$, and write $\beta^{(m)}(t)$ for the
length of the block $B_t^{(m)}$ of the $m$th order Gijswijt sequence $A^{(m)}$. Then there is a
$t \ge 1$ such that $A^{(m)}(\beta^{(m)}(t)) = n$ and $\beta^{(m)}(t)$ is the position of the
first occurrence of $n$ in $A^{(m)}$; that is, the first $n$ in $A^{(m)}$ is the last term of the
block $B_t^{(m)}$.

Source: Levi van de Pol, *The Growth Rate of Gijswijt's Sequence*, Journal of Integer Sequences
28 (2025), Article 25.4.6, Lemma 7 (`jis-2025-25.4.6-lem-7`). -/
public theorem gijswijtFirstOccurrence_eq_blockLength {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) :
    ∃ t, 1 ≤ t ∧ gijswijtTerm m (gijswijtBlockLength m t) = n ∧
      gijswijtBlockLength m t = gijswijtFirstOccurrence m n := by
  have hex_mem : ∃ l, n ∈ gijswijtPrefix m l := by
    simpa [Nat.add_sub_cancel' hmn] using exists_large_term (n - m) hm
  have hex_k : {k | 1 ≤ k ∧ gijswijtTerm m k = n}.Nonempty := by
    obtain ⟨l, hl⟩ := hex_mem
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hl
    have hil := (List.getElem?_eq_some_iff.mp hi).1
    rw [prefix_length] at hil
    refine ⟨i + 1, by omega, ?_⟩
    have h1 := get_of_prefix (prefix_mono m (show i + 1 ≤ l by omega)) (i := i)
      (by simp [prefix_length])
    have h2 := term_eq_get (q := m) (k := i + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h2
    rw [h2] at h1
    exact Option.some.inj (h1.trans hi)
  let p := gijswijtFirstOccurrence m n
  have hp : 1 ≤ p ∧ gijswijtTerm m p = n := Nat.sInf_mem hex_k
  by_cases hnm : n = m
  · subst hnm
    have hp1 : p = 1 := le_antisymm
      (Nat.sInf_le ⟨le_rfl, by simp [gijswijtTerm, gijswijtPrefix, curlingNumber_nil, hm]⟩) hp.1
    exact ⟨1, le_rfl, by simp [gijswijtBlockLength_one, gijswijtTerm, gijswijtPrefix,
      curlingNumber_nil, hm], by rw [gijswijtBlockLength_one]; exact hp1.symm⟩
  · -- `m < n`, so `gijswijtTerm m (p + 1) = m`.
    have hprev : n ∉ gijswijtPrefix m (p - 1) := by
      intro hmem
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
      have hil := (List.getElem?_eq_some_iff.mp hi).1
      rw [prefix_length] at hil
      have h1 := get_of_prefix (prefix_mono m (show i + 1 ≤ p - 1 by omega)) (i := i)
        (by simp [prefix_length])
      have h2 := term_eq_get (q := m) (k := i + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h2
      rw [h2] at h1
      have hle : p ≤ i + 1 := Nat.sInf_le ⟨by omega, Option.some.inj (h1.trans hi)⟩
      omega
    have hmem_p : n ∈ gijswijtPrefix m ((p - 1) + 1) := by
      rw [show (p - 1) + 1 = p by omega]
      exact List.mem_of_getElem? (by rw [term_eq_get hp.1, hp.2])
    have hret : gijswijtTerm m (p + 1) = m := by
      have := order_after_first hm hprev hmem_p
      rwa [show p - 1 + 2 = p + 1 by omega] at this
    -- Find largest `t ≥ 1` with `β(t) ≤ p`.
    have hbound : ∃ t, 1 ≤ t ∧ p < gijswijtBlockLength m t := by
      refine ⟨p + 1, by omega, ?_⟩
      induction p with
      | zero => simp [gijswijtBlockLength_one]
      | succ k ih =>
        have := blockLength_strictMono hm (by omega : 1 ≤ k + 1)
          (by omega : k + 1 < k + 1 + 1)
        omega
    classical
    let t' := Nat.find hbound
    have ht' : 1 ≤ t' ∧ p < gijswijtBlockLength m t' := Nat.find_spec hbound
    have ht'2 : 2 ≤ t' := by
      by_contra! hlt
      have ht'1 : t' = 1 := by omega
      rw [ht'1, gijswijtBlockLength_one] at ht'
      omega
    let t := t' - 1
    have ht1 : 1 ≤ t := by omega
    have htle : gijswijtBlockLength m t ≤ p := by
      by_contra! hgt
      have := Nat.find_min' hbound ⟨ht1, hgt⟩
      omega
    have hteq : gijswijtBlockLength m t = p := by
      apply le_antisymm htle
      by_contra! hlt
      by_cases hmul : p ≤ (m + 1) * gijswijtBlockLength m t
      · -- `p` lies in `copies (m + 1) B_t`, so `n` already occurred in `B_t`.
        obtain ⟨hBt, _, _, _⟩ := block_and_glue hm ht1
        have hcp := copies_prefix_eq hm hBt
        have hblen : (gijswijtBlock m t).length = gijswijtBlockLength m t := prefix_length _ _
        rw [hblen] at hcp
        have hget : (gijswijtPrefix m ((m + 1) * gijswijtBlockLength m t))[p - 1]? = some n := by
          rw [← get_of_prefix (prefix_mono m hmul) (by rw [prefix_length]; omega),
            term_eq_get hp.1, hp.2]
        rw [← hcp, copies_get (by rw [hblen]; omega)] at hget
        have hmem_Bt : n ∈ gijswijtBlock m t := List.mem_of_getElem? hget
        exact hprev ((prefix_mono m (by omega : gijswijtBlockLength m t ≤ p - 1)).subset hmem_Bt)
      · -- `(m + 1) * β(t) < p` and `A(p + 1) = m`, so `β(t + 1) ≤ p`, contradicting `p < β(t')`.
        have hrec : gijswijtBlockLength m t' =
            sInf {k | (m + 1) * gijswijtBlockLength m t < k ∧ gijswijtTerm m (k + 1) = m} := by
          obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
          rw [show t' = t + 1 by omega, hv]; rfl
        have hle' : gijswijtBlockLength m t' ≤ p := hrec.symm ▸ Nat.sInf_le ⟨by omega, hret⟩
        omega
    exact ⟨t, ht1, by rw [hteq, hp.2], hteq⟩

/-- **Concatenated glue strings at first occurrences are blocks of the next order.** Let $m \ge 1$
and $n \ge m + 1$. For $j \ge 1$ let $t(j, n)$ be the least $t \ge 1$ such that the block
$B^{(j)}_t$ of the $j$th order Gijswijt sequence has length equal to the position of the first
occurrence of $n$ in that sequence (this position is taken to be $0$ if $n$ does not occur), and
$t(j, n) = 0$ if there is no such $t$. Then the concatenated glue string $T^{(m)}_{t(m,n)}$
equals the block $B^{(m+1)}_{t(m+1,n)}$.

Source: Levi van de Pol, *The Growth Rate of Gijswijt's Sequence*, Journal of Integer Sequences
28 (2025), Article 25.4.6, Lemma 9 (`jis-2025-25.4.6-lem-9`). -/
public theorem gijswijtGlueConcat_blockIndex {m n : ℕ} (hm : 1 ≤ m) (hmn : m + 1 ≤ n) :
    gijswijtGlueConcat m (gijswijtBlockIndex m n) =
      gijswijtBlock (m + 1) (gijswijtBlockIndex (m + 1) n) := by
  have h1 : {t | 1 ≤ t ∧ gijswijtBlockLength m t = gijswijtFirstOccurrence m n}.Nonempty := by
    obtain ⟨t, ht, _, heq⟩ := gijswijtFirstOccurrence_eq_blockLength hm (by omega : m ≤ n)
    exact ⟨t, ht, heq⟩
  have h2 : {t | 1 ≤ t ∧ gijswijtBlockLength (m + 1) t =
      gijswijtFirstOccurrence (m + 1) n}.Nonempty := by
    obtain ⟨t, ht, _, heq⟩ := gijswijtFirstOccurrence_eq_blockLength (by omega : 1 ≤ m + 1) hmn
    exact ⟨t, ht, heq⟩
  let t1 := gijswijtBlockIndex m n
  let t2 := gijswijtBlockIndex (m + 1) n
  have ht1 : 1 ≤ t1 ∧ gijswijtBlockLength m t1 = gijswijtFirstOccurrence m n := Nat.sInf_mem h1
  have ht2 : 1 ≤ t2 ∧ gijswijtBlockLength (m + 1) t2 = gijswijtFirstOccurrence (m + 1) n :=
    Nat.sInf_mem h2
  obtain ⟨hB1, hdrop1, _, hpref1⟩ := block_and_glue hm ht1.1
  -- Get `gijswijtTerm m (β(t1)) = n` and minimality of `β(t1)`.
  obtain ⟨t1', ht1', hterm1', heq1'⟩ := gijswijtFirstOccurrence_eq_blockLength hm (by omega : m ≤ n)
  have hterm1 : gijswijtTerm m (gijswijtBlockLength m t1) = n := by
    rw [ht1.2, ← heq1', hterm1']
  have ht1_2 : 2 ≤ t1 := by
    by_contra! hlt
    have ht1_eq : t1 = 1 := by omega
    rw [ht1_eq, gijswijtBlockLength_one] at hterm1
    simp [gijswijtTerm, gijswijtPrefix, curlingNumber_nil, hm] at hterm1
    omega
  have hTpos : 0 < (gijswijtGlueConcat m t1).length := by
    have := glueConcat_length_strictMono hm (by decide : 1 ≤ 1) (by omega : 1 < t1)
    simpa [gijswijtGlueConcat_one] using this
  -- Show `|T_{t1}^{(m)}| = gijswijtFirstOccurrence (m + 1) n`.
  have hlen_eq : (gijswijtGlueConcat m t1).length = gijswijtFirstOccurrence (m + 1) n := by
    apply le_antisymm
    · -- `n` cannot occur strictly before `|T_{t1}|` in `A^{(m+1)}`, because `T_{t1} <:+ B_{t1}`.
      obtain ⟨t2', ht2', hterm2', heq2'⟩ :=
        gijswijtFirstOccurrence_eq_blockLength (by omega : 1 ≤ m + 1) hmn
      have hp2 : 1 ≤ gijswijtFirstOccurrence (m + 1) n ∧
          gijswijtTerm (m + 1) (gijswijtFirstOccurrence (m + 1) n) = n := by
        refine ⟨?_, by rw [← heq2', hterm2']⟩
        rw [← heq2']
        obtain ⟨hB2', _, _, _⟩ := block_and_glue (by omega : 1 ≤ m + 1) ht2'
        have := hB2'.gap_lt
        simp only [gijswijtBlock, prefix_length] at this; omega
      by_contra! hlt
      let k := gijswijtFirstOccurrence (m + 1) n
      have hgetT : (gijswijtGlueConcat m t1)[k - 1]? = some n := by
        rw [hpref1, ← get_of_prefix (prefix_mono (m + 1) (show k ≤ (gijswijtGlueConcat m t1).length
          by omega)) (by rw [prefix_length]; omega), term_eq_get hp2.1, hp2.2]
      rw [← hdrop1, List.getElem?_drop] at hgetT
      let pos := (gijswijtBlock m t1).length - (gijswijtGlueConcat m t1).length + (k - 1)
      have hposlt : pos + 1 < gijswijtBlockLength m t1 := by
        have hlenB : (gijswijtBlock m t1).length = gijswijtBlockLength m t1 := prefix_length _ _
        have hgap := hB1.gap_lt
        omega
      have hterm_pos : gijswijtTerm m (pos + 1) = n := by
        have h1' := get_of_prefix (prefix_mono m (show pos + 1 ≤ gijswijtBlockLength m t1
          by omega)) (i := pos) (by simp [prefix_length])
        have h2' := term_eq_get (q := m) (k := pos + 1) (by omega)
        simp only [Nat.add_sub_cancel] at h2'
        rw [h2'] at h1'
        exact Option.some.inj (h1'.trans hgetT)
      have hle : gijswijtFirstOccurrence m n ≤ pos + 1 := Nat.sInf_le ⟨by omega, hterm_pos⟩
      omega
    · -- `gijswijtTerm (m + 1) |T_{t1}| = n`, so `gijswijtFirstOccurrence (m + 1) n ≤ |T_{t1}|`.
      apply Nat.sInf_le
      refine ⟨hTpos, ?_⟩
      have hlastB : (gijswijtBlock m t1)[(gijswijtBlock m t1).length - 1]? = some n := by
        have hlenB : (gijswijtBlock m t1).length = gijswijtBlockLength m t1 := prefix_length _ _
        have hBpos : 1 ≤ gijswijtBlockLength m t1 := by
          have := hB1.gap_lt; omega
        rw [hlenB]
        exact (term_eq_get hBpos).trans (by rw [hterm1])
      let lenT := (gijswijtGlueConcat m t1).length
      have hlastT : (gijswijtGlueConcat m t1)[lenT - 1]? = some n := by
        rw [← hdrop1, List.getElem?_drop]
        have := hB1.gap_lt
        rwa [show (gijswijtBlock m t1).length - lenT + (lenT - 1) =
          (gijswijtBlock m t1).length - 1 by omega]
      rw [hpref1, term_eq_get hTpos] at hlastT
      exact Option.some.inj hlastT
  rw [hpref1, hlen_eq, ← ht2.2]
  rfl

/-- **Concatenated glue strings inside a block of the next order.** Let $m \ge 1$ and $u \ge 2$,
and for exponents $a_1, \ldots, a_{u-1}$ let
$W(a) = (B^{(m+1)}_{u-1})^{a_{u-1}} \cdots (B^{(m+1)}_1)^{a_1}$ be the word in the blocks of the
$(m+1)$th order Gijswijt sequence. (a) If $t \ge 1$ and the concatenated glue string $T^{(m)}_t$
is a proper prefix of $B^{(m+1)}_u$, then $T^{(m)}_t = W(a)$ for some
$a_1, \ldots, a_{u-1} \in \{0, \ldots, m\}$. (b) For all $a_1, \ldots, a_{u-1} \in \{0, \ldots, m\}$
with $a_1 \ne 0$, there is $t \ge 1$ such that $T^{(m)}_t$ is a proper prefix of $B^{(m+1)}_u$ and
$W(a) = T^{(m)}_t$.

Source: Levi van de Pol, *The Growth Rate of Gijswijt's Sequence*, Journal of Integer Sequences
28 (2025), Article 25.4.6, Lemma 16 (`jis-2025-25.4.6-lem-16`). -/
public theorem gijswijtGlueConcat_blockWord {m u : ℕ} (hm : 1 ≤ m) (hu : 2 ≤ u) :
    (∀ t, 1 ≤ t → gijswijtGlueConcat m t <+: gijswijtBlock (m + 1) u →
        (gijswijtGlueConcat m t).length < (gijswijtBlock (m + 1) u).length →
        ∃ a : ℕ → ℕ, (∀ i, 1 ≤ i → i < u → a i ≤ m) ∧
          gijswijtGlueConcat m t = gijswijtBlockWord (m + 1) u a) ∧
    (∀ a : ℕ → ℕ, (∀ i, 1 ≤ i → i < u → a i ≤ m) → a 1 ≠ 0 →
      ∃ t, 1 ≤ t ∧ gijswijtGlueConcat m t <+: gijswijtBlock (m + 1) u ∧
        (gijswijtGlueConcat m t).length < (gijswijtBlock (m + 1) u).length ∧
        gijswijtBlockWord (m + 1) u a = gijswijtGlueConcat m t) := by
  constructor
  · intro t ht hpre hlen
    have hcurl : curlingNumber (gijswijtGlueConcat m t) ≤ m :=
      ((gijswijtGlueConcat_iff_prefix hm _).mpr ⟨t, ht, rfl⟩).2
    obtain ⟨a, ha, heq⟩ := (gijswijtProperPrefix_curling_iff hm (by omega : 1 ≤ u) _).mp
      ⟨hpre, hlen, by omega⟩
    refine ⟨a, ?_, heq⟩
    intro i hi1 hiu
    by_contra! hgt
    have hai : a i = m + 1 := by have := ha i hi1 hiu; omega
    have hmax := curlingNumber_blockWord_of_max hm (by omega : 1 ≤ u) a ha ⟨i, hi1, hiu, hai⟩
    rw [← heq] at hmax
    omega
  · intro a ha ha1
    have hcurl := curlingNumber_blockWord_le hm hu a ha ha1
    have hpp := (gijswijtProperPrefix_curling_iff hm (by omega : 1 ≤ u) _).mpr
      ⟨a, fun i hi1 hiu => (ha i hi1 hiu).trans (Nat.le_succ m), rfl⟩
    have hpref : gijswijtBlockWord (m + 1) u a =
        gijswijtPrefix (m + 1) (gijswijtBlockWord (m + 1) u a).length :=
      eq_prefix hpp.1
    obtain ⟨t, ht, heq⟩ := (gijswijtGlueConcat_iff_prefix hm _).mp ⟨hpref, hcurl⟩
    exact ⟨t, ht, heq ▸ hpp.1, heq ▸ hpp.2.1, heq⟩

private theorem blockWord_succ_eq (q u : ℕ) (hu : 1 ≤ u) (a : ℕ → ℕ) :
    gijswijtBlockWord q (u + 1) a =
      copies (a u) (gijswijtBlock q u) ++ gijswijtBlockWord q u a := by
  have h : u = (u - 1).succ := by omega
  unfold gijswijtBlockWord
  rw [Nat.add_sub_cancel, h, List.range_succ, List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.map_cons, List.flatten_cons, Nat.succ_eq_add_one, copies]
  rw [show u - 1 + 1 = u by omega]

private theorem blockWord_length_lt {q u : ℕ} (hq : 1 ≤ q) (hu : 1 ≤ u) (a : ℕ → ℕ)
    (ha : ∀ i, 1 ≤ i → i < u → a i ≤ q) :
    (gijswijtBlockWord q u a).length < gijswijtBlockLength q u := by
  obtain ⟨n, rfl⟩ : ∃ n, u = n + 1 := ⟨u - 1, by omega⟩
  induction n with
  | zero =>
    rw [gijswijtBlockWord_one, gijswijtBlockLength_one]; simp
  | succ n ih =>
    have hu' : 1 ≤ n + 1 := by omega
    rw [blockWord_succ_eq q (n + 1) hu' a, List.length_append, copies_length,
      blockLength_succ hq hu']
    have hih := ih (by omega) (fun i hi1 hiu => ha i hi1 (by omega))
    have hlen : (gijswijtBlock q (n + 1)).length = gijswijtBlockLength q (n + 1) :=
      prefix_length _ _
    have ha_top := ha (n + 1) hu' (by omega)
    have hmul : a (n + 1) * gijswijtBlockLength q (n + 1) ≤
        q * gijswijtBlockLength q (n + 1) := Nat.mul_le_mul_right _ ha_top
    have hpos := glue_length_pos hq hu'
    rw [hlen, Nat.add_mul, one_mul]
    omega

/-- Block words with exponents `≤ q` are determined uniquely by their lengths. -/
private theorem blockWord_inj {q u : ℕ} (hq : 1 ≤ q) (hu : 1 ≤ u) {a b : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i < u → a i ≤ q) (hb : ∀ i, 1 ≤ i → i < u → b i ≤ q)
    (heq : gijswijtBlockWord q u a = gijswijtBlockWord q u b) :
    ∀ i, 1 ≤ i → i < u → a i = b i := by
  obtain ⟨n, rfl⟩ : ∃ n, u = n + 1 := ⟨u - 1, by omega⟩
  induction n with
  | zero => intro i hi1 hiu; omega
  | succ n ih =>
    have hu' : 1 ≤ n + 1 := by omega
    have hlen_eq := congrArg List.length heq
    rw [blockWord_succ_eq q (n + 1) hu' a, blockWord_succ_eq q (n + 1) hu' b] at heq hlen_eq
    simp only [List.length_append, copies_length, gijswijtBlock, prefix_length] at hlen_eq
    have hla := blockWord_length_lt hq hu' a (fun i hi1 hiu => ha i hi1 (by omega))
    have hlb := blockWord_length_lt hq hu' b (fun i hi1 hiu => hb i hi1 (by omega))
    have htop : a (n + 1) = b (n + 1) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.mul_le_mul_right (gijswijtBlockLength q (n + 1)) (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul] at this; omega
      · have := Nat.mul_le_mul_right (gijswijtBlockLength q (n + 1)) (Nat.succ_le_of_lt hgt)
        rw [Nat.succ_mul] at this; omega
    rw [htop] at heq
    have htail := List.append_cancel_left heq
    have hih := ih (by omega) (fun i hi1 hiu => ha i hi1 (by omega))
      (fun i hi1 hiu => hb i hi1 (by omega)) htail
    intro i hi1 hiu
    by_cases hi : i = n + 1
    · rw [hi, htop]
    · exact hih i hi1 (by omega)

/-- For `1 ≤ k ≤ q + 1`, the `k`-th concatenated glue string of order `q` is `k - 1` copies of
`q + 1`. -/
private theorem glueConcat_small {q k : ℕ} (hq : 1 ≤ q) (hk1 : 1 ≤ k) (hkq : k ≤ q + 1) :
    gijswijtGlueConcat q k = List.replicate (k - 1) (q + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  induction n with
  | zero => simp [gijswijtGlueConcat_one]
  | succ n ih =>
    have hprev := ih (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hprev ⊢
    have hrep_curl : ∀ r, 1 ≤ r → curlingNumber (List.replicate r (q + 1)) = r := by
      intro r hr
      apply le_antisymm
      · unfold curlingNumber
        refine sup_le (Finset.sup_le ?_) hr
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_range] at hx
        obtain ⟨_, l, _, hl1, hxl, _⟩ := hx
        simp only [List.length_replicate] at hxl
        have : x ≤ x * l := Nat.le_mul_of_pos_right x (by omega)
        change x ≤ r
        omega
      · have hne : ([q + 1] : List ℕ) ≠ [] := by simp
        have hcp : copies r [q + 1] = List.replicate r (q + 1) := by
          clear hprev ih hkq hk1 hq hr
          induction r with
          | zero => rfl
          | succ j ihj => rw [copies_succ, ihj, List.replicate_succ]; rfl
        exact le_curling_of_suffix (by omega) hne ⟨[], by simp [hcp]⟩
    -- Show `List.replicate (n + 1) (q + 1)` is a prefix of `A^{(q+1)}` with curling number `≤ q`.
    have hpref_prev : List.replicate n (q + 1) = gijswijtPrefix (q + 1) n := by
      have := ((gijswijtGlueConcat_iff_prefix hq _).mpr ⟨n + 1, by omega, hprev.symm⟩).1
      simpa [List.length_replicate] using this
    have hpref_next : List.replicate (n + 1) (q + 1) = gijswijtPrefix (q + 1) (n + 1) := by
      rw [gijswijtPrefix, ← hpref_prev, List.replicate_succ']
      congr 1
      by_cases hn0 : n = 0
      · subst hn0; simp [curlingNumber_nil]
      · rw [hrep_curl n (by omega), max_eq_left (by omega)]
    have hcurl_next : curlingNumber (List.replicate (n + 1) (q + 1)) ≤ q := by
      rw [hrep_curl (n + 1) (by omega)]; omega
    obtain ⟨t, ht1, ht_eq⟩ := (gijswijtGlueConcat_iff_prefix hq _).mp
      ⟨by simpa [List.length_replicate] using hpref_next, hcurl_next⟩
    have ht_gt : n + 1 < t := by
      by_contra! hle
      have hlen := glueConcat_length_mono hq ht1 hle
      rw [← ht_eq, hprev, List.length_replicate, List.length_replicate] at hlen
      omega
    have ht_lt : t < n + 3 := by
      by_contra! hge
      have h1 := glueConcat_length_strictMono hq (by omega : 1 ≤ n + 1) (by omega : n + 1 < n + 2)
      have h2 := glueConcat_length_strictMono hq (by omega : 1 ≤ n + 2) (by omega : n + 2 < t)
      rw [hprev, List.length_replicate] at h1
      rw [← ht_eq, List.length_replicate] at h2
      omega
    have hteq : t = n + 2 := by omega
    rw [← hteq, ht_eq]

/-- **Bounds on the block lengths of order $m+1$.** Let $m \ge 1$ and $u \ge 2$. Write
$\beta^{(m+1)}(u)$ for the length of the block $B_u^{(m+1)}$ of the $(m+1)$th order Gijswijt
sequence, and $\tau^{(m)}(t)$ for the length of $T_t^{(m)} = S_1^{(m)} \cdots S_{t-1}^{(m)}$, the
concatenation of the first $t - 1$ glue strings of order $m$. Then
$\tau^{(m)}(m (m+1)^{u-2}) \le \beta^{(m+1)}(u) \le \tau^{(m)}((m+1)^{u-1} + 1)$, and the second
inequality is strict when $u = m + 3$.

Source: Levi van de Pol, *The Growth Rate of Gijswijt's Sequence*, Journal of Integer Sequences
28 (2025), Article 25.4.6, Lemma 17 (`jis-2025-25.4.6-lem-17`). -/
public theorem gijswijtBlockLength_estimates {m u : ℕ} (hm : 1 ≤ m) (hu : 2 ≤ u) :
    (gijswijtGlueConcat m (m * (m + 1) ^ (u - 2))).length ≤ gijswijtBlockLength (m + 1) u ∧
      gijswijtBlockLength (m + 1) u ≤ (gijswijtGlueConcat m ((m + 1) ^ (u - 1) + 1)).length ∧
      (u = m + 3 →
        gijswijtBlockLength (m + 1) u < (gijswijtGlueConcat m ((m + 1) ^ (u - 1) + 1)).length) := by
  -- Find the least `M ≥ 1` with `β^{(m+1)}(u) ≤ |T_M^{(m)}|`.
  have hex : ∃ t, 1 ≤ t ∧ gijswijtBlockLength (m + 1) u ≤ (gijswijtGlueConcat m t).length := by
    refine ⟨gijswijtBlockLength (m + 1) u + 1, by omega, ?_⟩
    induction gijswijtBlockLength (m + 1) u with
    | zero => simp
    | succ k ih =>
      have := glueConcat_length_strictMono hm (by omega : 1 ≤ k + 1)
        (by omega : k + 1 < k + 1 + 1)
      omega
  classical
  let M := Nat.find hex
  have hM : 1 ≤ M ∧ gijswijtBlockLength (m + 1) u ≤ (gijswijtGlueConcat m M).length :=
    Nat.find_spec hex
  have hM2 : 2 ≤ M := by
    by_contra! hlt
    have hM1 : M = 1 := by omega
    have hle : gijswijtBlockLength (m + 1) u ≤ (gijswijtGlueConcat m 1).length := by
      simpa [hM1] using hM.2
    rw [gijswijtGlueConcat_one] at hle
    have hpos : 0 < gijswijtBlockLength (m + 1) u := by
      have := blockLength_strictMono (by omega : 1 ≤ m + 1) (by decide : 1 ≤ 1)
        (by omega : 1 < u)
      rw [gijswijtBlockLength_one] at this; omega
    simp at hle; omega
  let N := M - 1
  have hN1 : 1 ≤ N := by omega
  have hMN : M = N + 1 := by omega
  have hNlt : (gijswijtGlueConcat m N).length < gijswijtBlockLength (m + 1) u := by
    by_contra! hge
    have := Nat.find_min' hex ⟨hN1, hge⟩
    omega
  -- Helper: `t ∈ {1, ..., N}` iff `T_t^{(m)}` is a proper prefix of `B_u^{(m+1)}`.
  have hpp_iff (t : ℕ) (ht : 1 ≤ t) :
      t ≤ N ↔ gijswijtGlueConcat m t <+: gijswijtBlock (m + 1) u ∧
        (gijswijtGlueConcat m t).length < (gijswijtBlock (m + 1) u).length := by
    obtain ⟨_, _, _, hpref⟩ := block_and_glue hm ht
    have hblen : (gijswijtBlock (m + 1) u).length = gijswijtBlockLength (m + 1) u :=
      prefix_length _ _
    constructor
    · intro hle
      have hlen : (gijswijtGlueConcat m t).length < gijswijtBlockLength (m + 1) u :=
        (glueConcat_length_mono hm ht hle).trans_lt hNlt
      refine ⟨?_, by rwa [hblen]⟩
      rw [hpref]
      exact prefix_mono (m + 1) hlen.le
    · rintro ⟨_, hlen⟩
      rw [hblen] at hlen
      by_contra! hgt
      have hge := glueConcat_length_mono hm hM.1 (show M ≤ t by omega)
      omega
  -- Count via finite tuples `Fin (u - 1) → Fin (m + 1)`.
  let toFun (f : Fin (u - 1) → Fin (m + 1)) : ℕ → ℕ :=
    fun i => if h : 1 ≤ i ∧ i < u then (f ⟨i - 1, by omega⟩).val else 0
  have htoFun_le (f : Fin (u - 1) → Fin (m + 1)) :
      ∀ i, 1 ≤ i → i < u → toFun f i ≤ m := by
    intro i hi1 hiu
    simp only [toFun, hi1, hiu, and_self, ↓reduceDIte]
    exact Nat.lt_succ_iff.mp (f ⟨i - 1, by omega⟩).isLt
  have htoFun_inj : Function.Injective (fun f => gijswijtBlockWord (m + 1) u (toFun f)) := by
    intro f g hfg
    have heq := blockWord_inj (by omega : 1 ≤ m + 1) (by omega : 1 ≤ u)
      (fun i hi1 hiu => (htoFun_le f i hi1 hiu).trans (Nat.le_succ m))
      (fun i hi1 hiu => (htoFun_le g i hi1 hiu).trans (Nat.le_succ m)) hfg
    funext ⟨j, hj⟩
    have h := heq (j + 1) (by omega) (by omega)
    simp only [toFun, show 1 ≤ j + 1 ∧ j + 1 < u by omega, Nat.add_sub_cancel] at h
    exact Fin.ext h
  -- Upper bound on `N`: `N ≤ (m + 1)^(u - 1)`.
  have hN_le : N ≤ (m + 1) ^ (u - 1) := by
    let S_t := (Finset.Icc 1 N)
    have hcard_t : S_t.card = N := by simp [S_t]
    have hmap : ∀ t ∈ S_t, ∃ f : Fin (u - 1) → Fin (m + 1),
        gijswijtGlueConcat m t = gijswijtBlockWord (m + 1) u (toFun f) := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      obtain ⟨hpre, hlen⟩ := (hpp_iff t ht.1).mp ht.2
      obtain ⟨a, ha, heq⟩ := (gijswijtGlueConcat_blockWord hm hu).1 t ht.1 hpre hlen
      refine ⟨fun j => ⟨a (j.val + 1), Nat.lt_succ_of_le (ha (j.val + 1) (by omega) (by omega))⟩,
        ?_⟩
      rw [heq]
      unfold gijswijtBlockWord
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [List.mem_reverse, List.mem_range] at hi
      simp [toFun, show 1 ≤ i + 1 ∧ i + 1 < u by omega]
    let φ (t : ℕ) : Fin (u - 1) → Fin (m + 1) :=
      if h : t ∈ S_t then (hmap t h).choose else fun _ => ⟨0, by omega⟩
    have hφ_inj : Set.InjOn φ S_t := by
      intro t₁ ht₁ t₂ ht₂ heq
      have ht₁' : t₁ ∈ S_t := ht₁
      have ht₂' : t₂ ∈ S_t := ht₂
      have h1 : gijswijtGlueConcat m t₁ = gijswijtBlockWord (m + 1) u (toFun (φ t₁)) := by
        simp only [φ, ht₁', ↓reduceDIte]; exact (hmap t₁ ht₁').choose_spec
      have h2 : gijswijtGlueConcat m t₂ = gijswijtBlockWord (m + 1) u (toFun (φ t₂)) := by
        simp only [φ, ht₂', ↓reduceDIte]; exact (hmap t₂ ht₂').choose_spec
      have hlen : (gijswijtGlueConcat m t₁).length = (gijswijtGlueConcat m t₂).length := by
        rw [h1, h2, heq]
      have ht₁_mem := Finset.mem_Icc.mp ht₁'
      have ht₂_mem := Finset.mem_Icc.mp ht₂'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := glueConcat_length_strictMono hm ht₁_mem.1 hlt; omega
      · have := glueConcat_length_strictMono hm ht₂_mem.1 hgt; omega
    calc N = S_t.card := hcard_t.symm
      _ = (S_t.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
      _ ≤ Fintype.card (Fin (u - 1) → Fin (m + 1)) := Finset.card_le_univ _
      _ = (m + 1) ^ (u - 1) := by simp
  -- Lower bound on `N`: `m * (m + 1)^(u - 2) ≤ N`.
  have hN_ge : m * (m + 1) ^ (u - 2) ≤ N := by
    let F := Finset.univ.filter (fun f : Fin (u - 1) → Fin (m + 1) => (f ⟨0, by omega⟩).val ≠ 0)
    have hFcard : F.card = m * (m + 1) ^ (u - 2) := by
      let e : {f : Fin (u - 1) → Fin (m + 1) // (f ⟨0, by omega⟩).val ≠ 0} ≃
          Fin m × (Fin (u - 2) → Fin (m + 1)) :=
        { toFun := fun ⟨f, hf⟩ =>
            (⟨(f ⟨0, by omega⟩).val - 1, by have := (f ⟨0, by omega⟩).isLt; omega⟩,
              fun j => f ⟨j.val + 1, by omega⟩)
          invFun := fun ⟨c, g⟩ =>
            ⟨fun i => if h : i.val = 0 then ⟨c.val + 1, by omega⟩
              else g ⟨i.val - 1, by omega⟩, by simp⟩
          left_inv := fun ⟨f, hf⟩ => by
            ext i
            by_cases hi : i.val = 0
            · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
              rw [hi']; simp; omega
            · simp [hi, show i.val - 1 + 1 = i.val by omega]
          right_inv := fun ⟨c, g⟩ => by
            ext
            · simp
            · simp }
      calc F.card = Fintype.card {f : Fin (u - 1) → Fin (m + 1) //
            (f ⟨0, by omega⟩).val ≠ 0} := (Fintype.card_subtype _).symm
        _ = Fintype.card (Fin m × (Fin (u - 2) → Fin (m + 1))) := Fintype.card_congr e
        _ = m * (m + 1) ^ (u - 2) := by simp
    have hmap : ∀ f ∈ F, ∃ t ∈ Finset.Icc 1 N,
        gijswijtBlockWord (m + 1) u (toFun f) = gijswijtGlueConcat m t := by
      intro f hf
      have hf0 : (f ⟨0, by omega⟩).val ≠ 0 := (Finset.mem_filter.mp hf).2
      have ha1 : toFun f 1 ≠ 0 := by
        simpa [toFun, show 1 ≤ 1 ∧ 1 < u by omega] using hf0
      obtain ⟨t, ht1, hpre, hlen, heq⟩ :=
        (gijswijtGlueConcat_blockWord hm hu).2 (toFun f) (htoFun_le f) ha1
      exact ⟨t, Finset.mem_Icc.mpr ⟨ht1, (hpp_iff t ht1).mpr ⟨hpre, hlen⟩⟩, heq⟩
    let ψ (f : Fin (u - 1) → Fin (m + 1)) : ℕ :=
      if h : f ∈ F then (hmap f h).choose else 0
    have hψ_mem : ∀ f ∈ F, ψ f ∈ Finset.Icc 1 N := by
      intro f hf; simpa [ψ, hf] using (hmap f hf).choose_spec.1
    have hψ_inj : Set.InjOn ψ F := by
      intro f₁ hf₁ f₂ hf₂ heq
      have hf₁' : f₁ ∈ F := hf₁
      have hf₂' : f₂ ∈ F := hf₂
      have h1 : gijswijtBlockWord (m + 1) u (toFun f₁) = gijswijtGlueConcat m (ψ f₁) := by
        simp only [ψ, hf₁', ↓reduceDIte]; exact (hmap f₁ hf₁').choose_spec.2
      have h2 : gijswijtBlockWord (m + 1) u (toFun f₂) = gijswijtGlueConcat m (ψ f₂) := by
        simp only [ψ, hf₂', ↓reduceDIte]; exact (hmap f₂ hf₂').choose_spec.2
      exact htoFun_inj (show gijswijtBlockWord (m + 1) u (toFun f₁) =
        gijswijtBlockWord (m + 1) u (toFun f₂) by rw [h1, h2, heq])
    calc m * (m + 1) ^ (u - 2) = F.card := hFcard.symm
      _ = (F.image ψ).card := (Finset.card_image_of_injOn hψ_inj).symm
      _ ≤ (Finset.Icc 1 N).card := Finset.card_le_card (Finset.image_subset_iff.mpr hψ_mem)
      _ = N := by simp
  refine ⟨?_, ?_, ?_⟩
  · have hpos : 1 ≤ m * (m + 1) ^ (u - 2) :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    exact (glueConcat_length_mono hm hpos hN_ge).trans hNlt.le
  · exact hM.2.trans (glueConcat_length_mono hm hM.1 (by omega))
  · intro hum
    -- When `u = m + 3`, `B_{m+2}^{(m+1)}` has `T_{m+2}^{(m+1)} = replicate (m+1) (m+2)` as a
    -- suffix, so its curling number is `≥ m + 1 > m`. Thus `N < (m + 1)^(u - 1)`.
    have hN_lt : N < (m + 1) ^ (u - 1) := by
      let f0 : Fin (u - 1) → Fin (m + 1) :=
        fun j => if j.val = m + 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hf0_word : gijswijtBlockWord (m + 1) u (toFun f0) = gijswijtBlock (m + 1) (m + 2) := by
        rw [hum, show m + 3 = (m + 2) + 1 by omega, blockWord_succ_eq (m + 1) (m + 2) (by omega)]
        have htop : toFun f0 (m + 2) = 1 := by simp [toFun, f0, hum]
        have hrest : gijswijtBlockWord (m + 1) (m + 2) (toFun f0) = [] := by
          unfold gijswijtBlockWord
          suffices ∀ l : List ℕ, (∀ i ∈ l, i < m + 1) →
              (l.map fun i => (List.replicate (toFun f0 (i + 1))
                (gijswijtBlock (m + 1) (i + 1))).flatten).flatten = [] by
            exact this _ (fun i hi => by rw [List.mem_reverse, List.mem_range] at hi; omega)
          intro l hl
          induction l with
          | nil => rfl
          | cons x xs ih =>
            have hx := hl x (by simp)
            have h0 : toFun f0 (x + 1) = 0 := by
              have hcond : 1 ≤ x + 1 ∧ x + 1 < u := by omega
              simp only [toFun, hcond, and_self, ↓reduceDIte,
                Nat.add_sub_cancel, f0, show x ≠ m + 1 by omega, ↓reduceIte]
            simp [h0, ih (fun y hy => hl y (by simp [hy]))]
        rw [htop, hrest, List.append_nil]; simp [copies]
      have hcurl_f0 : m + 1 ≤ curlingNumber (gijswijtBlockWord (m + 1) u (toFun f0)) := by
        rw [hf0_word]
        have hgc := glueConcat_small (q := m + 1) (k := m + 2) (by omega) (by omega) (by omega)
        obtain ⟨_, hdrop, _, _⟩ := block_and_glue (q := m + 1) (t := m + 2) (by omega) (by omega)
        have hsuf : List.replicate (m + 1) (m + 2) <:+ gijswijtBlock (m + 1) (m + 2) := by
          rw [← show m + 2 - 1 = m + 1 by omega, ← hgc, ← hdrop]
          exact List.drop_suffix _ _
        have hcp : copies (m + 1) [m + 2] = List.replicate (m + 1) (m + 2) := by
          have : ∀ k, copies k [m + 2] = List.replicate k (m + 2) := fun k => by
            induction k with
            | zero => rfl
            | succ j ihj => rw [copies_succ, ihj, List.replicate_succ]; rfl
          exact this (m + 1)
        exact le_curling_of_suffix (by omega) (by simp) (hcp.symm ▸ hsuf)
      -- Repeat the counting map `φ` and note `f0 ∉ S_t.image φ`.
      let S_t := Finset.Icc 1 N
      have hmap : ∀ t ∈ S_t, ∃ f : Fin (u - 1) → Fin (m + 1),
          gijswijtGlueConcat m t = gijswijtBlockWord (m + 1) u (toFun f) := by
        intro t ht
        rw [Finset.mem_Icc] at ht
        obtain ⟨hpre, hlen⟩ := (hpp_iff t ht.1).mp ht.2
        obtain ⟨a, ha, heq⟩ := (gijswijtGlueConcat_blockWord hm hu).1 t ht.1 hpre hlen
        refine ⟨fun j => ⟨a (j.val + 1), Nat.lt_succ_of_le (ha (j.val + 1) (by omega) (by omega))⟩,
          ?_⟩
        rw [heq]
        unfold gijswijtBlockWord
        congr 1
        apply List.map_congr_left
        intro i hi
        rw [List.mem_reverse, List.mem_range] at hi
        simp [toFun, show 1 ≤ i + 1 ∧ i + 1 < u by omega]
      let φ (t : ℕ) : Fin (u - 1) → Fin (m + 1) :=
        if h : t ∈ S_t then (hmap t h).choose else fun _ => ⟨0, by omega⟩
      have hφ_inj : Set.InjOn φ S_t := by
        intro t₁ ht₁ t₂ ht₂ heq
        have ht₁' : t₁ ∈ S_t := ht₁
        have ht₂' : t₂ ∈ S_t := ht₂
        have h1 : gijswijtGlueConcat m t₁ = gijswijtBlockWord (m + 1) u (toFun (φ t₁)) := by
          simp only [φ, ht₁', ↓reduceDIte]; exact (hmap t₁ ht₁').choose_spec
        have h2 : gijswijtGlueConcat m t₂ = gijswijtBlockWord (m + 1) u (toFun (φ t₂)) := by
          simp only [φ, ht₂', ↓reduceDIte]; exact (hmap t₂ ht₂').choose_spec
        have hlen : (gijswijtGlueConcat m t₁).length = (gijswijtGlueConcat m t₂).length := by
          rw [h1, h2, heq]
        have ht₁_mem := Finset.mem_Icc.mp ht₁'
        have ht₂_mem := Finset.mem_Icc.mp ht₂'
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := glueConcat_length_strictMono hm ht₁_mem.1 hlt; omega
        · have := glueConcat_length_strictMono hm ht₂_mem.1 hgt; omega
      have hf0_not : f0 ∉ S_t.image φ := by
        intro hmem
        obtain ⟨t, ht, hft⟩ := Finset.mem_image.mp hmem
        have h1 : gijswijtGlueConcat m t = gijswijtBlockWord (m + 1) u (toFun f0) := by
          rw [← hft]; simp only [φ, ht, ↓reduceDIte]; exact (hmap t ht).choose_spec
        have hle := ((gijswijtGlueConcat_iff_prefix hm _).mpr ⟨t, (Finset.mem_Icc.mp ht).1, rfl⟩).2
        rw [h1] at hle
        omega
      have hss : S_t.image φ ⊂ Finset.univ :=
        Finset.ssubset_univ_iff.mpr (fun heq => hf0_not (heq ▸ Finset.mem_univ f0))
      calc N = S_t.card := by simp [S_t]
        _ = (S_t.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
        _ < Fintype.card (Fin (u - 1) → Fin (m + 1)) := Finset.card_lt_card hss
        _ = (m + 1) ^ (u - 1) := by simp
    exact hM.2.trans_lt (glueConcat_length_strictMono hm hM.1 (by omega))

/-- **Length estimates for concatenated glue strings.** Let $m \ge 1$ and $t \ge 2$, write
$\tau^{(m)}(t)$ for the length of the concatenated glue string $T^{(m)}_t$ and $\beta^{(m+1)}$ for
the block lengths of the $(m+1)$th order Gijswijt sequence, and let $c$ be the least natural
number with $t \le (m+1)^c$, that is, $c = \lceil \log_{m+1} t \rceil$. Then
$\beta^{(m+1)}(c) \le \tau^{(m)}(t) \le \beta^{(m+1)}(c + 2)$.

Source: Levi van de Pol, *The Growth Rate of Gijswijt's Sequence*, Journal of Integer Sequences
28 (2025), Article 25.4.6, Proposition 18 (`jis-2025-25.4.6-prop-18`). -/
public theorem gijswijtGlueConcat_length_estimates {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) :
    gijswijtBlockLength (m + 1) (Nat.clog (m + 1) t) ≤ (gijswijtGlueConcat m t).length ∧
      (gijswijtGlueConcat m t).length ≤ gijswijtBlockLength (m + 1) (Nat.clog (m + 1) t + 2) := by
  let c := Nat.clog (m + 1) t
  have hc1 : 1 ≤ c := by
    have : 0 < c := Nat.clog_pos (by omega) (by omega)
    omega
  have hle_pow : t ≤ (m + 1) ^ c := Nat.le_pow_clog (by omega) t
  have hpow_lt : (m + 1) ^ (c - 1) < t := Nat.pow_pred_clog_lt_self (m + 1) (by omega : 1 < t)
  constructor
  · by_cases hc : c = 1
    · change gijswijtBlockLength (m + 1) c ≤ (gijswijtGlueConcat m t).length
      rw [hc, gijswijtBlockLength_one]
      have := glueConcat_length_strictMono hm (by decide : 1 ≤ 1) (by omega : 1 < t)
      rw [gijswijtGlueConcat_one] at this; simp at this; omega
    · have hc2 : 2 ≤ c := by omega
      have h1 := (gijswijtBlockLength_estimates hm hc2).2.1
      exact h1.trans (glueConcat_length_mono hm (by omega) (by omega))
  · have h2 := (gijswijtBlockLength_estimates hm (u := c + 2) (by omega)).1
    simp only [Nat.add_sub_cancel] at h2
    have htm : t ≤ m * (m + 1) ^ c := hle_pow.trans (Nat.le_mul_of_pos_left _ (by omega))
    exact (glueConcat_length_mono hm (by omega) htm).trans h2

/-- For `q ≥ 2`, `T_{q + 2}^{(q)} = replicate (q + 2) (q + 1) ++ [q + 2]`. -/
private theorem glueConcat_add_two {q : ℕ} (hq : 1 ≤ q) :
    gijswijtGlueConcat q (q + 2) = List.replicate (q + 2) (q + 1) ++ [q + 2] := by
  have hrep_curl : ∀ r, 1 ≤ r → curlingNumber (List.replicate r (q + 1)) = r := by
    intro r hr
    apply le_antisymm
    · unfold curlingNumber
      refine sup_le (Finset.sup_le ?_) hr
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨_, l, _, hl1, hxl, _⟩ := hx
      simp only [List.length_replicate] at hxl
      have : x ≤ x * l := Nat.le_mul_of_pos_right x (by omega)
      change x ≤ r
      omega
    · have hcp : copies r [q + 1] = List.replicate r (q + 1) := by
        have : ∀ k, copies k [q + 1] = List.replicate k (q + 1) := fun k => by
          induction k with
          | zero => rfl
          | succ j ihj => rw [copies_succ, ihj, List.replicate_succ]; rfl
        exact this r
      exact le_curling_of_suffix (by omega) (by simp : ([q + 1] : List ℕ) ≠ [])
        ⟨[], by simp [hcp]⟩
  have hpref_rep : ∀ r ≤ q + 2, gijswijtPrefix (q + 1) r = List.replicate r (q + 1) := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [gijswijtPrefix, ih (by omega), List.replicate_succ']
      congr 1
      by_cases hr0 : r = 0
      · subst hr0; simp [curlingNumber_nil]
      · rw [hrep_curl r (by omega), max_eq_left (by omega)]
  have hpref_end : gijswijtPrefix (q + 1) (q + 3) =
      List.replicate (q + 2) (q + 1) ++ [q + 2] := by
    rw [gijswijtPrefix, hpref_rep (q + 2) le_rfl, hrep_curl (q + 2) (by omega),
      max_eq_right (by omega)]
  have hcurl_end : curlingNumber (List.replicate (q + 2) (q + 1) ++ [q + 2]) ≤ q := by
    by_contra! hgt
    obtain ⟨k, Y, hk, hYne, hs⟩ := exists_copies_suffix hq hgt
    have hlast_in : q + 2 ∈ Y := by
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hYsuf : Y <:+ List.replicate (q + 2) (q + 1) ++ [q + 2] := (copies_tail Y a).trans hs
      obtain ⟨X, hX⟩ := hYsuf
      have hYlast : Y[Y.length - 1]? = some (q + 2) := by
        have := congrArg
          (fun l : List ℕ => l[(List.replicate (q + 2) (q + 1) ++ [q + 2]).length - 1]?) hX
        have hlen := congrArg List.length hX
        simp only [List.length_append, List.length_replicate, List.length_cons,
          List.length_nil] at hlen this
        have hYpos := List.length_pos_iff.mpr hYne
        rw [List.getElem?_append_right (by omega),
          show q + 2 + 1 - 1 - X.length = Y.length - 1 by omega] at this
        simpa using this
      exact List.mem_of_getElem? hYlast
    obtain ⟨X, hX⟩ := hs
    obtain ⟨a, rfl⟩ : ∃ a, k = a + 2 := ⟨k - 2, by omega⟩
    rw [show a + 2 = (a + 1) + 1 by omega, copies_add (b := 1),
      show copies 1 Y = Y by simp [copies], ← List.append_assoc] at hX
    have hYpos := List.length_pos_iff.mpr hYne
    have hpre_sub : X ++ copies (a + 1) Y <+: List.replicate (q + 2) (q + 1) := by
      have hlen := congrArg List.length hX
      simp only [List.length_append, List.length_replicate, List.length_cons,
        List.length_nil] at hlen
      have htake := congrArg (List.take (X ++ copies (a + 1) Y).length) hX
      rw [List.take_left, List.take_append_of_le_length (by simp; omega)] at htake
      exact ⟨(List.replicate (q + 2) (q + 1)).drop (X ++ copies (a + 1) Y).length, by
        have := List.take_append_drop (X ++ copies (a + 1) Y).length
          (List.replicate (q + 2) (q + 1))
        rwa [← htake] at this⟩
    have hmem_pre : q + 2 ∈ X ++ copies (a + 1) Y :=
      List.mem_append_right X ((copies_tail Y a).subset hlast_in)
    have hmem_rep := hpre_sub.subset hmem_pre
    have := List.eq_of_mem_replicate hmem_rep
    omega
  obtain ⟨t, ht1, ht_eq⟩ := (gijswijtGlueConcat_iff_prefix hq _).mp
    ⟨by simpa [List.length_append, List.length_replicate] using hpref_end.symm, hcurl_end⟩
  have hprev := glueConcat_small hq (k := q + 1) (by omega) le_rfl
  have ht_gt : q + 1 < t := by
    by_contra! hle
    have hlen := glueConcat_length_mono hq ht1 hle
    rw [← ht_eq, hprev] at hlen
    simp at hlen
  have ht_le : t ≤ q + 2 := by
    by_contra! hgt
    have hlen1 := glueConcat_length_strictMono hq (by omega : 1 ≤ q + 1)
      (by omega : q + 1 < q + 2)
    have hlen2 := glueConcat_length_strictMono hq (by omega : 1 ≤ q + 2) hgt
    obtain ⟨_, _, _, hpref_q2⟩ := block_and_glue hq (by omega : 1 ≤ q + 2)
    have hcurl_q2 := ((gijswijtGlueConcat_iff_prefix hq _).mpr ⟨q + 2, by omega, rfl⟩).2
    rw [hprev, List.length_replicate, Nat.add_sub_cancel] at hlen1
    rw [← ht_eq, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil] at hlen2
    have hlen_le : (gijswijtGlueConcat q (q + 2)).length ≤ q + 2 := by omega
    rw [hpref_q2, hpref_rep _ hlen_le, hrep_curl _ (by omega)] at hcurl_q2
    omega
  have hteq : t = q + 2 := by omega
  rw [hteq] at ht_eq
  exact ht_eq.symm

/-- For every `m ≥ 1`, the first occurrence of `m + 3` in `A^{(m+1)}` ends block `m + 3`. -/
private theorem blockIndex_add_two {m : ℕ} (hm : 1 ≤ m) :
    gijswijtBlockIndex (m + 1) (m + 3) = m + 3 := by
  let q := m + 1
  have hq : 1 ≤ q := by omega
  have ht_eq : gijswijtGlueConcat q (q + 2) = List.replicate (q + 2) (q + 1) ++ [q + 2] :=
    glueConcat_add_two hq
  -- `T_{q+2}^{(q)}` has `q + 2 = m + 3` at its end and nowhere earlier in `B_{q+2}^{(q)}`.
  have hfo_eq : gijswijtFirstOccurrence q (q + 2) = gijswijtBlockLength q (q + 2) := by
    obtain ⟨t0, ht0, hterm0, heq0⟩ := gijswijtFirstOccurrence_eq_blockLength hq
      (by omega : q ≤ q + 2)
    have hfo_le : gijswijtFirstOccurrence q (q + 2) ≤ gijswijtBlockLength q (q + 2) := by
      apply Nat.sInf_le
      obtain ⟨hB, hdrop, _, _⟩ := block_and_glue hq (by omega : 1 ≤ q + 2)
      have hBpos : 1 ≤ gijswijtBlockLength q (q + 2) := by
        have := hB.gap_lt; simp only [gijswijtBlock, prefix_length] at this; omega
      refine ⟨hBpos, ?_⟩
      have hlastT : (gijswijtGlueConcat q (q + 2))[(gijswijtGlueConcat q (q + 2)).length - 1]? =
          some (q + 2) := by
        rw [ht_eq]; simp
      have hlastB : (gijswijtBlock q (q + 2))[(gijswijtBlock q (q + 2)).length - 1]? =
          some (q + 2) := by
        have := hB.gap_lt
        let lenT := (gijswijtGlueConcat q (q + 2)).length
        have hTpos : 0 < lenT := by dsimp only [lenT]; rw [ht_eq]; simp
        rw [show (gijswijtBlock q (q + 2)).length - 1 =
          (gijswijtBlock q (q + 2)).length - lenT + (lenT - 1) by omega,
          ← List.getElem?_drop, hdrop]
        exact hlastT
      rw [show (gijswijtBlock q (q + 2)).length = gijswijtBlockLength q (q + 2) from
        prefix_length _ _] at hlastB
      change (gijswijtPrefix q (gijswijtBlockLength q (q + 2)))[
        gijswijtBlockLength q (q + 2) - 1]? = some (q + 2) at hlastB
      rw [term_eq_get hBpos] at hlastB
      exact Option.some.inj hlastB
    have ht0_le : t0 ≤ q + 2 := by
      by_contra! hgt
      have := blockLength_strictMono hq (by omega : 1 ≤ q + 2) hgt
      omega
    have ht0_ge : q + 2 ≤ t0 := by
      by_contra! hlt
      have hmem : q + 2 ∈ gijswijtBlock q (q + 1) := by
        have hle : gijswijtBlockLength q t0 ≤ gijswijtBlockLength q (q + 1) := by
          rcases eq_or_lt_of_le (show t0 ≤ q + 1 by omega) with rfl | hlt'
          · exact le_rfl
          · exact (blockLength_strictMono hq ht0 hlt').le
        have hBpos : 1 ≤ gijswijtBlockLength q t0 := by
          obtain ⟨hB0, _, _, _⟩ := block_and_glue hq ht0
          have := hB0.gap_lt; simp only [gijswijtBlock, prefix_length] at this; omega
        have hmem0 : q + 2 ∈ gijswijtBlock q t0 :=
          List.mem_of_getElem? ((term_eq_get hBpos).trans (by rw [hterm0]))
        exact (prefix_mono q hle).subset hmem0
      have hall : ∀ k, 1 ≤ k → k ≤ q + 1 → ∀ x ∈ gijswijtBlock q k, x ≤ q + 1 := by
        intro k hk1 hkq
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        induction j with
        | zero =>
          intro x hx; rw [gijswijtBlock_one hq] at hx; simp at hx; omega
        | succ j ih =>
          obtain ⟨hBj, _, _, _⟩ := block_and_glue hq (by omega : 1 ≤ j + 1)
          obtain ⟨_, _, hEqj, _⟩ := block_step hq (by omega : 1 ≤ j + 1) hBj
          have hS_sub : gijswijtGlue q (j + 1) <:+ gijswijtGlueConcat q (j + 2) := by
            rw [show j + 2 = (j + 1) + 1 by omega, glueConcat_succ q (j + 1) (by omega)]
            exact List.suffix_append _ _
          have hgc_j := glueConcat_small hq (k := j + 2) (by omega) (by omega)
          intro x hx
          rw [hEqj, List.mem_append] at hx
          rcases hx with hx | hx
          · exact ih (by omega) (by omega) x (mem_copies hx)
          · have hx' := hS_sub.subset hx
            rw [hgc_j] at hx'
            have := List.eq_of_mem_replicate hx'; omega
      have := hall (q + 1) (by omega) le_rfl (q + 2) hmem
      omega
    have ht0_eq : t0 = q + 2 := by omega
    rw [← heq0, ht0_eq]
  change gijswijtBlockIndex q (q + 2) = q + 2
  unfold gijswijtBlockIndex
  apply le_antisymm
  · exact Nat.sInf_le ⟨by omega, hfo_eq.symm⟩
  · apply le_csInf (show {t | 1 ≤ t ∧ gijswijtBlockLength q t =
      gijswijtFirstOccurrence q (q + 2)}.Nonempty from ⟨q + 2, by omega, hfo_eq.symm⟩)
    intro t ⟨ht1, hteq'⟩
    rw [hfo_eq] at hteq'
    by_contra! hlt
    have := blockLength_strictMono hq ht1 hlt
    omega

/-- **Recursive estimate for the block index.** Let $m \ge 1$ and $n \ge m + 3$, and for $k \ge 1$
let $t(k, n)$ be the index $t$ such that the first occurrence of $n$ in the $k$th order Gijswijt
sequence $A^{(k)}$ is the last element of the block $B_t^{(k)}$ of $A^{(k)}$. Then
$m (m+1)^{t(m+1,n) - 2} \le t(m, n) \le (m+1)^{t(m+1,n) - 1} + 1$, and the second inequality is
strict when $n = m + 3$.

Source: Levi van de Pol, *The Growth Rate of Gijswijt's Sequence*, Journal of Integer Sequences
28 (2025), Article 25.4.6, Proposition 19 (`jis-2025-25.4.6-prop-19`). -/
public theorem gijswijtBlockIndex_estimates {m n : ℕ} (hm : 1 ≤ m) (hn : m + 3 ≤ n) :
    m * (m + 1) ^ (gijswijtBlockIndex (m + 1) n - 2) ≤ gijswijtBlockIndex m n ∧
      gijswijtBlockIndex m n ≤ (m + 1) ^ (gijswijtBlockIndex (m + 1) n - 1) + 1 ∧
      (n = m + 3 → gijswijtBlockIndex m n < (m + 1) ^ (gijswijtBlockIndex (m + 1) n - 1) + 1) := by
  let u := gijswijtBlockIndex (m + 1) n
  let t := gijswijtBlockIndex m n
  have ht1 : 1 ≤ t := by
    have hne : {k | 1 ≤ k ∧ gijswijtBlockLength m k = gijswijtFirstOccurrence m n}.Nonempty := by
      obtain ⟨k, hk, _, heq⟩ := gijswijtFirstOccurrence_eq_blockLength hm (by omega : m ≤ n)
      exact ⟨k, hk, heq⟩
    exact (Nat.sInf_mem hne).1
  have hu2 : 2 ≤ u := by
    have hne : {k | 1 ≤ k ∧ gijswijtBlockLength (m + 1) k =
        gijswijtFirstOccurrence (m + 1) n}.Nonempty := by
      obtain ⟨k, hk, _, heq⟩ :=
        gijswijtFirstOccurrence_eq_blockLength (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ n)
      exact ⟨k, hk, heq⟩
    have hu1 : 1 ≤ u := (Nat.sInf_mem hne).1
    by_contra! hlt
    have hu_eq : u = 1 := by omega
    obtain ⟨k, hk, hterm, heq⟩ :=
      gijswijtFirstOccurrence_eq_blockLength (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ n)
    have hbl : gijswijtBlockLength (m + 1) u = gijswijtFirstOccurrence (m + 1) n :=
      (Nat.sInf_mem hne).2
    rw [hu_eq, gijswijtBlockLength_one] at hbl
    rw [heq, ← hbl] at hterm
    simp [gijswijtTerm, gijswijtPrefix, curlingNumber_nil] at hterm
    omega
  have hlen_eq : (gijswijtGlueConcat m t).length = gijswijtBlockLength (m + 1) u := by
    have h := congrArg List.length (gijswijtGlueConcat_blockIndex hm (by omega : m + 1 ≤ n))
    simpa [gijswijtBlock, prefix_length] using h
  obtain ⟨hlow, hhigh, hstrict⟩ := gijswijtBlockLength_estimates hm hu2
  rw [← hlen_eq] at hlow hhigh hstrict
  change m * (m + 1) ^ (u - 2) ≤ t ∧ t ≤ (m + 1) ^ (u - 1) + 1 ∧
    (n = m + 3 → t < (m + 1) ^ (u - 1) + 1)
  refine ⟨?_, ?_, ?_⟩
  · by_contra! hlt
    have := glueConcat_length_strictMono hm ht1 hlt
    omega
  · by_contra! hgt
    have := glueConcat_length_strictMono hm (by omega) hgt
    omega
  · intro hnm
    have hu_eq : u = m + 3 := by dsimp only [u]; rw [hnm]; exact blockIndex_add_two hm
    have hlt := hstrict hu_eq
    by_contra! hge
    have := glueConcat_length_mono hm (by omega) hge
    omega

private theorem glue_length_small {q k : ℕ} (hq : 1 ≤ q) (hk1 : 1 ≤ k) (hkq : k ≤ q) :
    (gijswijtGlue q k).length = 1 := by
  have h1 := glueConcat_small hq hk1 (by omega)
  have h2 := glueConcat_small hq (k := k + 1) (by omega) (by omega)
  have hlen := congrArg List.length (glueConcat_succ q k hk1)
  rw [List.length_append, h1, h2] at hlen
  simp only [List.length_replicate, Nat.add_sub_cancel] at hlen
  omega

private theorem glue_length_add_one {q : ℕ} (hq : 1 ≤ q) :
    (gijswijtGlue q (q + 1)).length = 3 := by
  have h1 := glueConcat_small hq (k := q + 1) (by omega) le_rfl
  have h2 := glueConcat_add_two hq
  have hlen := congrArg List.length (glueConcat_succ q (q + 1) (by omega))
  rw [List.length_append, h1, h2] at hlen
  simp only [List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, Nat.add_sub_cancel] at hlen
  omega

/-- Base case `u = 7` of Lemma 20 for all `m ≥ 1`: `β^{(m)}(7) < 4 * (m + 1)^6`. -/
private theorem blockLength_seven_lt {m : ℕ} (hm : 1 ≤ m) :
    gijswijtBlockLength m 7 < 4 * (m + 1) ^ 6 := by
  by_cases hm1 : m = 1
  · subst hm1
    -- Compute `β^{(2)}(1..4) = 1, 4, 13, 42` and bound `|T_4|, |T_5|, |T_6|, |T_7|`.
    have hb2_1 : gijswijtBlockLength 2 1 = 1 := gijswijtBlockLength_one 2
    have hb2_2 : gijswijtBlockLength 2 2 = 4 := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, blockLength_succ (by omega) (by omega), hb2_1,
        glue_length_small (by omega) (by omega) (by omega)]
    have hb2_3 : gijswijtBlockLength 2 3 = 13 := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, blockLength_succ (by omega) (by omega), hb2_2,
        glue_length_small (by omega) (by omega) (by omega)]
    have hb2_4 : gijswijtBlockLength 2 4 = 42 := by
      rw [show (4 : ℕ) = 3 + 1 by rfl, blockLength_succ (by omega) (by omega), hb2_3,
        glue_length_add_one (q := 2) (by omega)]
    have hT2 : (gijswijtGlueConcat 1 2).length = 1 := by
      rw [glueConcat_small (by omega) (by omega) (by omega)]; simp
    have hT3 : (gijswijtGlueConcat 1 3).length = 4 := by
      rw [glueConcat_add_two (q := 1) (by omega)]; simp
    have hb1_1 : gijswijtBlockLength 1 1 = 1 := gijswijtBlockLength_one 1
    have hb1_2 : gijswijtBlockLength 1 2 = 3 := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, blockLength_succ (by omega) (by omega), hb1_1,
        glue_length_small (by omega) (by omega) (by omega)]
    have hb1_3 : gijswijtBlockLength 1 3 = 9 := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, blockLength_succ (by omega) (by omega), hb1_2,
        glue_length_add_one (q := 1) (by omega)]
    -- Use Lemma 16(b) with `m = 1, u = 4` to get `T_{t_a}, T_{t_b}, T_{t_c}` of lengths 5, 14, 18.
    have hbw_len (a : ℕ → ℕ) : (gijswijtBlockWord 2 4 a).length =
        a 3 * 13 + a 2 * 4 + a 1 * 1 := by
      rw [show (4 : ℕ) = 3 + 1 by rfl, blockWord_succ_eq 2 3 (by omega),
        show (3 : ℕ) = 2 + 1 by rfl, blockWord_succ_eq 2 2 (by omega),
        show (2 : ℕ) = 1 + 1 by rfl, blockWord_succ_eq 2 1 (by omega), gijswijtBlockWord_one]
      simp [copies_length, gijswijtBlock, prefix_length, hb2_1, hb2_2, hb2_3, Nat.add_assoc]
    obtain ⟨ta, hta1, _, _, hta_eq⟩ := (gijswijtGlueConcat_blockWord (m := 1) (u := 4)
      (by omega) (by omega)).2 (fun i => if i = 1 ∨ i = 2 then 1 else 0)
      (by intro i hi1 hiu; split_ifs <;> omega) (by simp)
    have hta_len : (gijswijtGlueConcat 1 ta).length = 5 := by
      rw [← hta_eq, hbw_len]; norm_num
    obtain ⟨tb, htb1, _, _, htb_eq⟩ := (gijswijtGlueConcat_blockWord (m := 1) (u := 4)
      (by omega) (by omega)).2 (fun i => if i = 1 ∨ i = 3 then 1 else 0)
      (by intro i hi1 hiu; split_ifs <;> omega) (by simp)
    have htb_len : (gijswijtGlueConcat 1 tb).length = 14 := by
      rw [← htb_eq, hbw_len]; norm_num
    obtain ⟨tc, htc1, _, _, htc_eq⟩ := (gijswijtGlueConcat_blockWord (m := 1) (u := 4)
      (by omega) (by omega)).2 (fun i => if i = 1 ∨ i = 2 ∨ i = 3 then 1 else 0)
      (by intro i hi1 hiu; split_ifs <;> omega) (by simp)
    have htc_len : (gijswijtGlueConcat 1 tc).length = 18 := by
      rw [← htc_eq, hbw_len]; norm_num
    have hta4 : 4 ≤ ta := by
      by_contra! hlt
      have := glueConcat_length_mono (by omega : 1 ≤ 1) hta1 (show ta ≤ 3 by omega)
      omega
    have htb5 : 5 ≤ tb := by
      by_contra! hlt
      have := glueConcat_length_mono (by omega : 1 ≤ 1) htb1 (show tb ≤ ta by omega)
      omega
    have htc6 : 6 ≤ tc := by
      by_contra! hlt
      have := glueConcat_length_mono (by omega : 1 ≤ 1) htc1 (show tc ≤ tb by omega)
      omega
    have hT4_le : (gijswijtGlueConcat 1 4).length ≤ 5 :=
      (glueConcat_length_mono (by omega) (by omega) hta4).trans hta_len.le
    have hT5_le : (gijswijtGlueConcat 1 5).length ≤ 14 :=
      (glueConcat_length_mono (by omega) (by omega) htb5).trans htb_len.le
    have hT6_le : (gijswijtGlueConcat 1 6).length ≤ 18 :=
      (glueConcat_length_mono (by omega) (by omega) htc6).trans htc_len.le
    -- Also `|T_{t(1,4)}^{(1)}| = β^{(2)}(4) = 42`, so `7 ≤ t(1, 4)` and `|T_7^{(1)}| ≤ 42`.
    have hT_t14 : (gijswijtGlueConcat 1 (gijswijtBlockIndex 1 4)).length = 42 := by
      have h := congrArg List.length (gijswijtGlueConcat_blockIndex (m := 1) (n := 4)
        (by omega) (by omega))
      rw [blockIndex_add_two (m := 1) (by omega)] at h
      simpa [gijswijtBlock, prefix_length, hb2_4] using h
    have ht14_ge7 : 7 ≤ gijswijtBlockIndex 1 4 := by
      by_contra! hlt
      have ht14_1 : 1 ≤ gijswijtBlockIndex 1 4 := by
        have hne : {t | 1 ≤ t ∧
            gijswijtBlockLength 1 t = gijswijtFirstOccurrence 1 4}.Nonempty := by
          obtain ⟨t, ht, _, heq⟩ := gijswijtFirstOccurrence_eq_blockLength (by omega : 1 ≤ 1)
            (by omega : 1 ≤ 4)
          exact ⟨t, ht, heq⟩
        exact (Nat.sInf_mem hne).1
      have := glueConcat_length_mono (by omega : 1 ≤ 1) ht14_1
        (show gijswijtBlockIndex 1 4 ≤ 6 by omega)
      omega
    have hT7_le : (gijswijtGlueConcat 1 7).length ≤ 42 :=
      (glueConcat_length_mono (by omega) (by omega) ht14_ge7).trans hT_t14.le
    -- Express `β^{(1)}(7)` via `|S_3|, |S_4|, |S_5|, |S_6|` and telescope!
    have hS_len (k : ℕ) (hk : 1 ≤ k) :
        (gijswijtGlueConcat 1 (k + 1)).length =
          (gijswijtGlueConcat 1 k).length + (gijswijtGlue 1 k).length := by
      rw [glueConcat_succ 1 k hk, List.length_append]
    have hS3 := hS_len 3 (by omega)
    have hS4 := hS_len 4 (by omega)
    have hS5 := hS_len 5 (by omega)
    have hS6 := hS_len 6 (by omega)
    have hb1_4 : gijswijtBlockLength 1 4 = 2 * 9 + (gijswijtGlue 1 3).length := by
      simpa [hb1_3] using blockLength_succ (q := 1) (t := 3) (by omega) (by omega)
    have hb1_5 : gijswijtBlockLength 1 5 =
        2 * gijswijtBlockLength 1 4 + (gijswijtGlue 1 4).length :=
      blockLength_succ (q := 1) (t := 4) (by omega) (by omega)
    have hb1_6 : gijswijtBlockLength 1 6 =
        2 * gijswijtBlockLength 1 5 + (gijswijtGlue 1 5).length :=
      blockLength_succ (q := 1) (t := 5) (by omega) (by omega)
    have hb1_7 : gijswijtBlockLength 1 7 =
        2 * gijswijtBlockLength 1 6 + (gijswijtGlue 1 6).length :=
      blockLength_succ (q := 1) (t := 6) (by omega) (by omega)
    have hS3' : (gijswijtGlueConcat 1 4).length = 4 + (gijswijtGlue 1 3).length := by
      simpa [hT3] using hS3
    have hS4' : (gijswijtGlueConcat 1 5).length =
        (gijswijtGlueConcat 1 4).length + (gijswijtGlue 1 4).length := hS4
    have hS5' : (gijswijtGlueConcat 1 6).length =
        (gijswijtGlueConcat 1 5).length + (gijswijtGlue 1 5).length := hS5
    have hS6' : (gijswijtGlueConcat 1 7).length =
        (gijswijtGlueConcat 1 6).length + (gijswijtGlue 1 6).length := hS6
    omega
  · -- `m ≥ 2`
    have hm2 : 2 ≤ m := by omega
    have hS1 : (gijswijtGlue m 1).length = 1 := glue_length_small hm (by omega) (by omega)
    have hS2 : (gijswijtGlue m 2).length = 1 := glue_length_small hm (by omega) (by omega)
    have hS3 : (gijswijtGlue m 3).length ≤ 3 := by
      by_cases hm3 : m = 2
      · subst hm3; rw [glue_length_add_one (q := 2) (by omega)]
      · rw [glue_length_small hm (by omega) (by omega)]; omega
    -- Bound `β^{(m+1)}(4) = (m+2)^3 + (m+2)^2 + (m+2) + 1`.
    have hb_next4 : gijswijtBlockLength (m + 1) 4 =
        (m + 2) ^ 3 + (m + 2) ^ 2 + (m + 2) + 1 := by
      have h1 : gijswijtBlockLength (m + 1) 1 = 1 := gijswijtBlockLength_one (m + 1)
      have h2 := blockLength_succ (q := m + 1) (t := 1) (by omega) (by omega)
      have h3 := blockLength_succ (q := m + 1) (t := 2) (by omega) (by omega)
      have h4 := blockLength_succ (q := m + 1) (t := 3) (by omega) (by omega)
      rw [glue_length_small (by omega) (by omega) (by omega)] at h2 h3 h4
      rw [h4, h3, h2, h1]; ring
    -- For `k ∈ {4, 5, 6}`, `|S_k^{(m)}| ≤ |T_{k+1}^{(m)}| ≤ β^{(m+1)}(4)`.
    have hS_le (k : ℕ) (hk4 : 4 ≤ k) (hk6 : k ≤ 6) :
        (gijswijtGlue m k).length ≤ gijswijtBlockLength (m + 1) 4 := by
      have hsub : (gijswijtGlue m k).length ≤ (gijswijtGlueConcat m (k + 1)).length := by
        rw [glueConcat_succ m k (by omega), List.length_append]; omega
      have hprop := (gijswijtGlueConcat_length_estimates hm (t := k + 1) (by omega)).2
      have hclog : Nat.clog (m + 1) (k + 1) ≤ 2 := by
        rw [Nat.clog_le_iff_le_pow (by omega)]
        have : 9 ≤ (m + 1) ^ 2 := by nlinarith
        omega
      have hmono : gijswijtBlockLength (m + 1) (Nat.clog (m + 1) (k + 1) + 2) ≤
          gijswijtBlockLength (m + 1) 4 := by
        rcases eq_or_lt_of_le (show Nat.clog (m + 1) (k + 1) + 2 ≤ 4 by omega) with heq | hlt
        · rw [heq]
        · exact (blockLength_strictMono (by omega) (by omega) hlt).le
      exact hsub.trans (hprop.trans hmono)
    have hS4 := hS_le 4 (by omega) (by omega)
    have hS5 := hS_le 5 (by omega) (by omega)
    have hS6 := hS_le 6 (by omega) (by omega)
    have hb1 : gijswijtBlockLength m 1 = 1 := gijswijtBlockLength_one m
    have hb2 := blockLength_succ hm (t := 1) (by omega)
    have hb3 := blockLength_succ hm (t := 2) (by omega)
    have hb4 := blockLength_succ hm (t := 3) (by omega)
    have hb5 := blockLength_succ hm (t := 4) (by omega)
    have hb6 := blockLength_succ hm (t := 5) (by omega)
    have hb7 := blockLength_succ hm (t := 6) (by omega)
    rw [hS1] at hb2
    rw [hS2] at hb3
    rw [hb_next4] at hS4 hS5 hS6
    set x := m + 1 with hx_def
    have hx3 : 3 ≤ x := by omega
    have hS4' : (gijswijtGlue m 4).length ≤ (x + 1) ^ 3 + (x + 1) ^ 2 + (x + 1) + 1 := by
      simpa [hx_def, Nat.add_assoc] using hS4
    have hS5' : (gijswijtGlue m 5).length ≤ (x + 1) ^ 3 + (x + 1) ^ 2 + (x + 1) + 1 := by
      simpa [hx_def, Nat.add_assoc] using hS5
    have hS6' : (gijswijtGlue m 6).length ≤ (x + 1) ^ 3 + (x + 1) ^ 2 + (x + 1) + 1 := by
      simpa [hx_def, Nat.add_assoc] using hS6
    have hβ7_le : gijswijtBlockLength m 7 ≤
        x ^ 6 + x ^ 5 + x ^ 4 + 3 * x ^ 3 +
          ((x + 1) ^ 3 + (x + 1) ^ 2 + (x + 1) + 1) * (x ^ 2 + x + 1) := by
      have h_eq : gijswijtBlockLength m 7 =
          x ^ 6 + x ^ 5 + x ^ 4 + (gijswijtGlue m 3).length * x ^ 3 +
            (gijswijtGlue m 4).length * x ^ 2 + (gijswijtGlue m 5).length * x +
            (gijswijtGlue m 6).length := by
        rw [hb7, hb6, hb5, hb4, hb3, hb2, hb1]; ring
      rw [h_eq]
      have h3m := Nat.mul_le_mul_right (x ^ 3) hS3
      have h4m := Nat.mul_le_mul_right (x ^ 2) hS4'
      have h5m := Nat.mul_le_mul_right x hS5'
      linarith
    have hpoly : x ^ 6 + x ^ 5 + x ^ 4 + 3 * x ^ 3 +
        ((x + 1) ^ 3 + (x + 1) ^ 2 + (x + 1) + 1) * (x ^ 2 + x + 1) < 4 * x ^ 6 := by
      obtain ⟨y, hy⟩ : ∃ y, x = y + 3 := ⟨x - 3, by omega⟩
      rw [hy]
      have hy0 : (0 : ℤ) ≤ (y : ℤ) := Nat.cast_nonneg y
      zify
      nlinarith [sq_nonneg (y : ℤ), sq_nonneg ((y : ℤ) ^ 2), sq_nonneg ((y : ℤ) ^ 3)]
    exact lt_of_le_of_lt hβ7_le hpoly

/-- The ratio `β^{(m)}(u) / (m + 1)^(u - 1)` is monotone in `u ≥ 1`. -/
private theorem blockLength_ratio_mono {m u₁ u₂ : ℕ} (hm : 1 ≤ m) (h1 : 1 ≤ u₁) (h : u₁ ≤ u₂) :
    (gijswijtBlockLength m u₁ : ℝ) / ((m : ℝ) + 1) ^ (u₁ - 1) ≤
      (gijswijtBlockLength m u₂ : ℝ) / ((m : ℝ) + 1) ^ (u₂ - 1) := by
  induction h with
  | refl => exact le_rfl
  | @step k hle ih =>
    have hk : 1 ≤ k := h1.trans hle
    refine ih.trans ?_
    have hsucc := blockLength_succ hm hk
    have hpos : (0 : ℝ) < ((m : ℝ) + 1) ^ k := by positivity
    have hpos1 : (0 : ℝ) < ((m : ℝ) + 1) ^ (k - 1) := by positivity
    rw [Nat.succ_sub_one, div_le_div_iff₀ hpos1 hpos]
    have hpow : ((m : ℝ) + 1) ^ k = ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (k - 1) := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    rw [hpow, hsucc]
    push_cast
    nlinarith

/-- Helper: `((m : ℝ) + 2) ^ (c - 1) ≤ ((m : ℝ) + 1) ^ ((c - 1) * (1.59 : ℝ))` for `m ≥ 1`. -/
private theorem rpow_159_bound {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) + 2) ≤ ((m : ℝ) + 1) ^ (1.59 : ℝ) := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have h100 : ((m : ℝ) + 2) ^ (100 : ℕ) ≤ ((m : ℝ) + 1) ^ (159 : ℕ) := by
    by_cases hm1 : m = 1
    · subst hm1; norm_num
    · have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
      have hsq : ((m : ℝ) + 2) ^ 2 ≤ ((m : ℝ) + 1) ^ 3 := by nlinarith
      have h150 : ((m : ℝ) + 2) ^ (100 : ℕ) ≤ ((m : ℝ) + 1) ^ (150 : ℕ) := by
        calc ((m : ℝ) + 2) ^ (100 : ℕ) = (((m : ℝ) + 2) ^ 2) ^ 50 := by ring
          _ ≤ (((m : ℝ) + 1) ^ 3) ^ 50 := pow_le_pow_left₀ (by positivity) hsq 50
          _ = ((m : ℝ) + 1) ^ (150 : ℕ) := by ring
      have hge1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
      exact h150.trans (pow_le_pow_right₀ hge1 (by norm_num : 150 ≤ 159))
  have h100' : (((m : ℝ) + 2) ^ (100 : ℝ)) ≤ (((m : ℝ) + 1) ^ (159 : ℝ)) := by
    simpa [Real.rpow_natCast] using h100
  have hroot := Real.rpow_le_rpow (by positivity) h100' (by norm_num : (0 : ℝ) ≤ (1 / 100 : ℝ))
  rw [← Real.rpow_mul hm2_pos.le, ← Real.rpow_mul hm1_pos.le] at hroot
  norm_num at hroot
  rwa [show (1.59 : ℝ) = 159 / 100 by norm_num]

/-- **Upper bound on block lengths.** Let $M_7 = 4$ and $M_{k+1} = M_k (1 + 9 (k+1)^{1.59} / 2^k)$
for $k \ge 7$. Then for all $m \ge 1$ and $u \ge 7$, the block lengths $\beta^{(m)}(u)$ of the
$m$th order Gijswijt sequence $A^{(m)}$ satisfy $\beta^{(m)}(u) / (m+1)^{u-1} < M_u$.

Source: Levi van de Pol, *The Growth Rate of Gijswijt's Sequence*, Journal of Integer Sequences
28 (2025), Article 25.4.6, Lemma 20 (`jis-2025-25.4.6-lem-20`). -/
public theorem gijswijtBlockLength_div_lt (M : ℕ → ℝ) (hM7 : M 7 = 4)
    (hM : ∀ k, 7 ≤ k → M (k + 1) = M k * (1 + 9 * ((k : ℝ) + 1) ^ (1.59 : ℝ) / 2 ^ k))
    {m u : ℕ} (hm : 1 ≤ m) (hu : 7 ≤ u) :
    (gijswijtBlockLength m u : ℝ) / ((m : ℝ) + 1) ^ (u - 1) < M u := by
  have hM_pos : ∀ k, 7 ≤ k → 0 < M k := by
    intro k hk
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 7 := ⟨k - 7, by omega⟩
    induction d with
    | zero => rw [Nat.zero_add, hM7]; norm_num
    | succ d ih =>
      rw [show d + 1 + 7 = (d + 7) + 1 by omega, hM (d + 7) (by omega)]
      have hih := ih (by omega)
      have hpos : (0 : ℝ) < 1 + 9 * (((d + 7 : ℕ) : ℝ) + 1) ^ (1.59 : ℝ) / 2 ^ (d + 7) := by
        positivity
      exact mul_pos hih hpos
  have hM_mono : ∀ k₁ k₂, 7 ≤ k₁ → k₁ ≤ k₂ → M k₁ ≤ M k₂ := by
    intro k₁ k₂ hk1 hle
    induction hle with
    | refl => exact le_rfl
    | @step k h1k ih =>
      refine ih.trans ?_
      rw [hM k (hk1.trans h1k)]
      have hpos : 0 < M k := hM_pos k (hk1.trans h1k)
      have hfac : (1 : ℝ) ≤ 1 + 9 * ((k : ℝ) + 1) ^ (1.59 : ℝ) / 2 ^ k := by
        have : (0 : ℝ) ≤ 9 * ((k : ℝ) + 1) ^ (1.59 : ℝ) / 2 ^ k := by positivity
        linarith
      nlinarith
  -- Prove by strong induction on `u ≥ 7` for all `m ≥ 1` simultaneously.
  suffices ∀ u, 7 ≤ u → ∀ m, 1 ≤ m →
      (gijswijtBlockLength m u : ℝ) / ((m : ℝ) + 1) ^ (u - 1) < M u from this u hu m hm
  intro u hu
  obtain ⟨d, rfl⟩ : ∃ d, u = d + 7 := ⟨u - 7, by omega⟩
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro m hm
    cases d with
    | zero =>
      rw [Nat.zero_add, hM7]
      have hpos : (0 : ℝ) < ((m : ℝ) + 1) ^ 6 := by positivity
      rw [div_lt_iff₀ hpos]
      exact_mod_cast blockLength_seven_lt hm
    | succ d =>
      let k := d + 7
      have hk7 : 7 ≤ k := by omega
      change (gijswijtBlockLength m (k + 1) : ℝ) / ((m : ℝ) + 1) ^ k < M (k + 1)
      have hih_k : (gijswijtBlockLength m k : ℝ) / ((m : ℝ) + 1) ^ (k - 1) < M k :=
        ih d (by omega) (by omega) m hm
      -- Bound `β^{(m)}(k + 1) / (m + 1)^k = β^{(m)}(k) / (m + 1)^{k-1} + |S_k^{(m)}| / (m + 1)^k`.
      have hsplit : (gijswijtBlockLength m (k + 1) : ℝ) / ((m : ℝ) + 1) ^ k =
          (gijswijtBlockLength m k : ℝ) / ((m : ℝ) + 1) ^ (k - 1) +
            ((gijswijtGlue m k).length : ℝ) / ((m : ℝ) + 1) ^ k := by
        rw [blockLength_succ hm (by omega : 1 ≤ k)]
        have hpos : ((m : ℝ) + 1) ^ (k - 1) ≠ 0 := by positivity
        have hpos' : ((m : ℝ) + 1) ≠ 0 := by positivity
        have hpow : ((m : ℝ) + 1) ^ k = ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (k - 1) := by
          rw [← pow_succ', show k - 1 + 1 = k by omega]
        push_cast
        rw [add_div, hpow, mul_div_mul_left _ _ hpos']
      -- Bound `|S_k^{(m)}| ≤ |T_{k+1}^{(m)}| ≤ β^{(m+1)}(c + 2)` where `c = clog (m + 1) (k + 1)`.
      let c := Nat.clog (m + 1) (k + 1)
      have hc1 : 1 ≤ c := by
        have : 0 < c := Nat.clog_pos (by omega) (by omega)
        omega
      have hc2_le : c + 2 ≤ k := by
        have hclog_le : c ≤ Nat.clog 2 (k + 1) := by
          rw [Nat.clog_le_iff_le_pow (by omega)]
          calc k + 1 ≤ 2 ^ Nat.clog 2 (k + 1) := Nat.le_pow_clog (by omega) (k + 1)
            _ ≤ (m + 1) ^ Nat.clog 2 (k + 1) := Nat.pow_le_pow_left (by omega) _
        have h2 : Nat.clog 2 (k + 1) + 2 ≤ k := by
          rw [show Nat.clog 2 (k + 1) + 2 ≤ k ↔ Nat.clog 2 (k + 1) ≤ k - 2 by omega,
            Nat.clog_le_iff_le_pow (by omega)]
          -- For `k ≥ 7`, `k + 1 ≤ 2 ^ (k - 2)`.
          obtain ⟨j, hj⟩ : ∃ j, k = j + 7 := ⟨k - 7, by omega⟩
          rw [hj, show j + 7 - 2 = j + 5 by omega]
          suffices ∀ n, n + 7 + 1 ≤ 2 ^ (n + 5) from this j
          intro n
          induction n with
          | zero => norm_num
          | succ n ihn =>
            have hpow_step : 2 ^ (n + 1 + 5) = 2 ^ (n + 5) * 2 := by
              rw [show n + 1 + 5 = (n + 5) + 1 by omega, pow_succ]
            have hpos : 1 ≤ 2 ^ (n + 5) := Nat.one_le_pow _ _ (by omega)
            rw [hpow_step]
            omega
        omega
      have hS_le_β : (gijswijtGlue m k).length ≤ gijswijtBlockLength (m + 1) (c + 2) := by
        have hsub : (gijswijtGlue m k).length ≤ (gijswijtGlueConcat m (k + 1)).length := by
          rw [glueConcat_succ m k (by omega), List.length_append]; omega
        exact hsub.trans (gijswijtGlueConcat_length_estimates hm (t := k + 1) (by omega)).2
      -- By IH (or base case `u ≤ 7`), `β^{(m+1)}(c + 2) / (m + 2)^{c + 1} < M k`.
      have hβ_lt : (gijswijtBlockLength (m + 1) (c + 2) : ℝ) / ((m : ℝ) + 2) ^ (c + 1) < M k := by
        by_cases hc7 : c + 2 ≤ 7
        · have h1 := blockLength_ratio_mono (m := m + 1) (by omega) (by omega : 1 ≤ c + 2) hc7
          have h2 : (gijswijtBlockLength (m + 1) 7 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) ^ 6 < 4 := by
            have hpos : (0 : ℝ) < (((m + 1 : ℕ) : ℝ) + 1) ^ 6 := by positivity
            rw [div_lt_iff₀ hpos]
            exact_mod_cast blockLength_seven_lt (m := m + 1) (by omega)
          have h3 : (4 : ℝ) ≤ M k := hM7 ▸ hM_mono 7 k le_rfl hk7
          have hcast : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
          rw [hcast] at h1 h2
          rw [show c + 2 - 1 = c + 1 by omega] at h1
          exact (h1.trans_lt h2).trans_le h3
        · have hc7' : 7 ≤ c + 2 := by omega
          have hih_c := ih (c + 2 - 7) (by omega) (by omega) (m + 1) (by omega)
          have hmono := hM_mono (c + 2) k hc7' hc2_le
          have hcast : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
          rw [show c + 2 - 7 + 7 = c + 2 by omega, hcast, show c + 2 - 1 = c + 1 by omega] at hih_c
          exact hih_c.trans_le hmono
      -- Bound `(m + 2)^(c + 1) / (m + 1)^k ≤ 9 * (k + 1)^1.59 / 2^k`.
      have hratio : ((m : ℝ) + 2) ^ (c + 1) / ((m : ℝ) + 1) ^ k ≤
          9 * ((k : ℝ) + 1) ^ (1.59 : ℝ) / 2 ^ k := by
        have hpow_lt : (m + 1) ^ (c - 1) < k + 1 :=
          Nat.pow_pred_clog_lt_self (m + 1) (by omega : 1 < k + 1)
        have hpow_le_r : (((m : ℝ) + 1) ^ (c - 1)) ≤ (k : ℝ) + 1 := by exact_mod_cast hpow_lt.le
        have h159 : ((m : ℝ) + 2) ^ (c - 1) ≤ ((k : ℝ) + 1) ^ (1.59 : ℝ) := by
          have hstep1 : ((m : ℝ) + 2) ^ (c - 1) ≤ (((m : ℝ) + 1) ^ (1.59 : ℝ)) ^ (c - 1) :=
            pow_le_pow_left₀ (by positivity) (rpow_159_bound hm) (c - 1)
          have hstep2 : (((m : ℝ) + 1) ^ (1.59 : ℝ)) ^ (c - 1) =
              (((m : ℝ) + 1) ^ (c - 1)) ^ (1.59 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast,
              ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
          have hstep3 : (((m : ℝ) + 1) ^ (c - 1)) ^ (1.59 : ℝ) ≤ ((k : ℝ) + 1) ^ (1.59 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hpow_le_r (by norm_num)
          exact (hstep1.trans_eq hstep2).trans hstep3
        have hquad : ((m : ℝ) + 2) ^ 2 / ((m : ℝ) + 1) ^ k ≤ 9 / 2 ^ k := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hbase : ((m : ℝ) + 2) * 2 ≤ 3 * ((m : ℝ) + 1) := by
            have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            linarith
          have hsq : ((m : ℝ) + 2) ^ 2 * 2 ^ 2 ≤ 9 * ((m : ℝ) + 1) ^ 2 := by nlinarith
          have h2le : (2 : ℝ) ≤ (m : ℝ) + 1 := by
            have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            linarith
          have hpow2 : (2 : ℝ) ^ (k - 2) ≤ ((m : ℝ) + 1) ^ (k - 2) :=
            pow_le_pow_left₀ (by norm_num) h2le _
          have hmul := mul_le_mul hsq hpow2 (by positivity) (by positivity)
          have h2k : (2 : ℝ) ^ 2 * (2 : ℝ) ^ (k - 2) = (2 : ℝ) ^ k := by
            rw [← pow_add, show 2 + (k - 2) = k by omega]
          have hmk : ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) ^ (k - 2) = ((m : ℝ) + 1) ^ k := by
            rw [← pow_add, show 2 + (k - 2) = k by omega]
          calc ((m : ℝ) + 2) ^ 2 * 2 ^ k
              = (((m : ℝ) + 2) ^ 2 * 2 ^ 2) * 2 ^ (k - 2) := by rw [mul_assoc, h2k]
            _ ≤ (9 * ((m : ℝ) + 1) ^ 2) * ((m : ℝ) + 1) ^ (k - 2) := hmul
            _ = 9 * ((m : ℝ) + 1) ^ k := by rw [mul_assoc, hmk]
        have hsplit_c : ((m : ℝ) + 2) ^ (c + 1) =
            ((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 2) ^ (c - 1) := by
          rw [← pow_add, show 2 + (c - 1) = c + 1 by omega]
        rw [hsplit_c, mul_div_right_comm]
        calc ((m : ℝ) + 2) ^ 2 / ((m : ℝ) + 1) ^ k * ((m : ℝ) + 2) ^ (c - 1)
            ≤ (9 / 2 ^ k) * ((k : ℝ) + 1) ^ (1.59 : ℝ) :=
              mul_le_mul hquad h159 (by positivity) (by positivity)
          _ = 9 * ((k : ℝ) + 1) ^ (1.59 : ℝ) / 2 ^ k := by ring
      -- Combine!
      have hS_bound : ((gijswijtGlue m k).length : ℝ) / ((m : ℝ) + 1) ^ k ≤
          M k * (9 * ((k : ℝ) + 1) ^ (1.59 : ℝ) / 2 ^ k) := by
        have hS_r : ((gijswijtGlue m k).length : ℝ) ≤
            (gijswijtBlockLength (m + 1) (c + 2) : ℝ) := by exact_mod_cast hS_le_β
        have hβ_mul : (gijswijtBlockLength (m + 1) (c + 2) : ℝ) ≤
            M k * ((m : ℝ) + 2) ^ (c + 1) := by
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ((m : ℝ) + 2) ^ (c + 1))).mp hβ_lt
          exact this.le
        calc ((gijswijtGlue m k).length : ℝ) / ((m : ℝ) + 1) ^ k
            ≤ (M k * ((m : ℝ) + 2) ^ (c + 1)) / ((m : ℝ) + 1) ^ k :=
              div_le_div_of_nonneg_right (hS_r.trans hβ_mul) (by positivity)
          _ = M k * (((m : ℝ) + 2) ^ (c + 1) / ((m : ℝ) + 1) ^ k) := by rw [mul_div_assoc]
          _ ≤ M k * (9 * ((k : ℝ) + 1) ^ (1.59 : ℝ) / 2 ^ k) :=
              mul_le_mul_of_nonneg_left hratio (hM_pos k hk7).le
      rw [hsplit, hM k hk7]
      linarith

/-- Concrete sequence `M` from Lemma 20. -/
private noncomputable def Mseq : ℕ → ℝ
  | 0 => 4
  | k + 1 => if 7 ≤ k then Mseq k * (1 + 9 * ((k : ℝ) + 1) ^ (1.59 : ℝ) / 2 ^ k) else 4

private theorem Mseq_seven : Mseq 7 = 4 := by
  simp [Mseq]

private theorem Mseq_succ {k : ℕ} (hk : 7 ≤ k) :
    Mseq (k + 1) = Mseq k * (1 + 9 * ((k : ℝ) + 1) ^ (1.59 : ℝ) / 2 ^ k) := by
  simp [Mseq, hk]

/-- Uniform upper bound `Mseq k < 2 ^ 35` for all `k ≥ 7`. -/
private theorem Mseq_lt (k : ℕ) (hk : 7 ≤ k) : Mseq k < (2 : ℝ) ^ 35 := by
  -- Show `Mseq (d + 7) ≤ 4 * Real.exp (∑ i ∈ Finset.range d, 36 * (3 / 4 : ℝ) ^ (i + 7))`.
  have hbound : ∀ d, Mseq (d + 7) ≤
      4 * Real.exp (∑ i ∈ Finset.range d, 36 * (3 / 4 : ℝ) ^ (i + 7)) := by
    intro d
    induction d with
    | zero => simp [Mseq_seven]
    | succ d ih =>
      rw [show d + 1 + 7 = (d + 7) + 1 by omega, Mseq_succ (by omega),
        Finset.sum_range_succ, Real.exp_add, ← mul_assoc]
      have hterm : 9 * (((d + 7 : ℕ) : ℝ) + 1) ^ (1.59 : ℝ) / 2 ^ (d + 7) ≤
          36 * (3 / 4 : ℝ) ^ (d + 7) := by
        have h159_le :
            (((d + 7 : ℕ) : ℝ) + 1) ^ (1.59 : ℝ) ≤ (((d + 7 : ℕ) : ℝ) + 1) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) (d + 7)])
            (by norm_num)
        have hsq_le : ∀ j, (((j + 7 : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * (3 / 2 : ℝ) ^ (j + 7) := by
          intro j
          induction j with
          | zero => norm_num
          | succ j ihj =>
            have hstep : (((j + 1 + 7 : ℕ) : ℝ) + 1) ^ 2 ≤
                (3 / 2 : ℝ) * (((j + 7 : ℕ) : ℝ) + 1) ^ 2 := by
              have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
              push_cast; nlinarith
            calc (((j + 1 + 7 : ℕ) : ℝ) + 1) ^ 2
                ≤ (3 / 2 : ℝ) * (((j + 7 : ℕ) : ℝ) + 1) ^ 2 := hstep
              _ ≤ (3 / 2 : ℝ) * (4 * (3 / 2 : ℝ) ^ (j + 7)) := by linarith
              _ = 4 * (3 / 2 : ℝ) ^ (j + 1 + 7) := by
                rw [show j + 1 + 7 = (j + 7) + 1 by omega, pow_succ']; ring
        have hdiv : 9 * (4 * (3 / 2 : ℝ) ^ (d + 7)) / 2 ^ (d + 7) =
            36 * (3 / 4 : ℝ) ^ (d + 7) := by
          have h1 : (3 / 2 : ℝ) ^ (d + 7) / (2 : ℝ) ^ (d + 7) = (3 / 4 : ℝ) ^ (d + 7) := by
            rw [← div_pow]; norm_num
          calc 9 * (4 * (3 / 2 : ℝ) ^ (d + 7)) / 2 ^ (d + 7)
              = 36 * ((3 / 2 : ℝ) ^ (d + 7) / 2 ^ (d + 7)) := by ring
            _ = 36 * (3 / 4 : ℝ) ^ (d + 7) := by rw [h1]
        calc 9 * (((d + 7 : ℕ) : ℝ) + 1) ^ (1.59 : ℝ) / 2 ^ (d + 7)
            ≤ 9 * (((d + 7 : ℕ) : ℝ) + 1) ^ 2 / 2 ^ (d + 7) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h159_le (by norm_num))
                (by positivity)
          _ ≤ 9 * (4 * (3 / 2 : ℝ) ^ (d + 7)) / 2 ^ (d + 7) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hsq_le d) (by norm_num))
                (by positivity)
          _ = 36 * (3 / 4 : ℝ) ^ (d + 7) := hdiv
      have hexp : 1 + 9 * (((d + 7 : ℕ) : ℝ) + 1) ^ (1.59 : ℝ) / 2 ^ (d + 7) ≤
          Real.exp (36 * (3 / 4 : ℝ) ^ (d + 7)) := by
        calc 1 + 9 * (((d + 7 : ℕ) : ℝ) + 1) ^ (1.59 : ℝ) / 2 ^ (d + 7)
            ≤ 1 + 36 * (3 / 4 : ℝ) ^ (d + 7) := by linarith
          _ ≤ Real.exp (36 * (3 / 4 : ℝ) ^ (d + 7)) := by
              linarith [Real.add_one_le_exp (36 * (3 / 4 : ℝ) ^ (d + 7))]
      have hMnn : 0 ≤ Mseq (d + 7) := by
        clear ih hexp hterm
        induction d with
        | zero => rw [Nat.zero_add, Mseq_seven]; norm_num
        | succ d ihd =>
          rw [show d + 1 + 7 = (d + 7) + 1 by omega, Mseq_succ (by omega)]
          exact mul_nonneg ihd (by positivity)
      exact mul_le_mul ih hexp (by positivity) (by positivity)
  have hsum : ∀ d, ∑ i ∈ Finset.range d, 36 * (3 / 4 : ℝ) ^ (i + 7) ≤ 20 := by
    intro d
    have hgeom : ∑ i ∈ Finset.range d, (3 / 4 : ℝ) ^ i = 4 * (1 - (3 / 4 : ℝ) ^ d) := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    have hpull : ∑ i ∈ Finset.range d, 36 * (3 / 4 : ℝ) ^ (i + 7) =
        36 * (3 / 4 : ℝ) ^ 7 * ∑ i ∈ Finset.range d, (3 / 4 : ℝ) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add]; ring
    rw [hpull, hgeom]
    have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ d := by positivity
    nlinarith [show (3 / 4 : ℝ) ^ 7 ≤ 1 / 7 by norm_num]
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 7 := ⟨k - 7, by omega⟩
  have h1 := hbound d
  have h2 : Real.exp (∑ i ∈ Finset.range d, 36 * (3 / 4 : ℝ) ^ (i + 7)) ≤ Real.exp 20 :=
    Real.exp_le_exp.mpr (hsum d)
  have h3 : Real.exp 20 < (3 : ℝ) ^ 20 := by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le
      (by norm_num)
  have h4 : (4 : ℝ) * (3 : ℝ) ^ 20 < (2 : ℝ) ^ 35 := by norm_num
  linarith

/-- Helper: `β^{(1)}(t) > 2 ^ t` for all `t ≥ 3`. -/
private theorem blockLength_one_gt_two_pow {t : ℕ} (ht : 3 ≤ t) :
    2 ^ t < gijswijtBlockLength 1 t := by
  obtain ⟨d, rfl⟩ : ∃ d, t = d + 3 := ⟨t - 3, by omega⟩
  induction d with
  | zero =>
    have hb1_1 : gijswijtBlockLength 1 1 = 1 := gijswijtBlockLength_one 1
    have hb1_2 : gijswijtBlockLength 1 2 = 3 := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, blockLength_succ (by omega) (by omega), hb1_1,
        glue_length_small (by omega) (by omega) (by omega)]
    have hb1_3 : gijswijtBlockLength 1 3 = 9 := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, blockLength_succ (by omega) (by omega), hb1_2,
        glue_length_add_one (q := 1) (by omega)]
    rw [Nat.zero_add, hb1_3]; norm_num
  | succ d ih =>
    rw [show d + 1 + 3 = (d + 3) + 1 by omega, blockLength_succ (q := 1) (by omega) (by omega),
      pow_succ']
    have hpos := glue_length_pos (q := 1) (t := d + 3) (by omega) (by omega)
    omega

/-- Helper: `gijswijtBlockIndex 1 4 ≤ 7`, hence `gijswijtFirstOccurrence 1 4 < 256`. -/
private theorem firstOccurrence_one_four_lt : gijswijtFirstOccurrence 1 4 < 256 := by
  -- Show `B_3^{(2)} ++ B_2^{(2)}` has curling number `≥ 2`, so `t(1, 4) ≤ 7`.
  have hB2_eq : gijswijtBlock 2 2 = [2, 2, 2, 3] := by
    obtain ⟨hB1, _, _, _⟩ := block_and_glue (q := 2) (t := 1) (by omega) (by omega)
    obtain ⟨_, _, hEq, _⟩ := block_step (q := 2) (u := 1) (by omega) (by omega) hB1
    have hS1 : gijswijtGlue 2 1 = [3] := by
      have h := glueConcat_small (q := 2) (k := 2) (by omega) (by omega) (by omega)
      rw [show (2 : ℕ) = 1 + 1 by rfl, glueConcat_succ 2 1 (by omega),
        gijswijtGlueConcat_one, List.nil_append] at h
      simpa using h
    rw [show (2 : ℕ) = 1 + 1 by rfl, hEq, gijswijtBlock_one (by omega), hS1]
    rfl
  have hB3_eq : gijswijtBlock 2 3 = copies 3 (gijswijtBlock 2 2) ++ [3] := by
    obtain ⟨hB2, _, _, _⟩ := block_and_glue (q := 2) (t := 2) (by omega) (by omega)
    obtain ⟨_, _, hEq, _⟩ := block_step (q := 2) (u := 2) (by omega) (by omega) hB2
    have hS2 : gijswijtGlue 2 2 = [3] := by
      have h1 := glueConcat_small (q := 2) (k := 2) (by omega) (by omega) (by omega)
      have h2 := glueConcat_small (q := 2) (k := 3) (by omega) (by omega) (by omega)
      have h3 := glueConcat_succ 2 2 (by omega)
      rw [h1, h2] at h3
      have : [3] ++ [3] = [3] ++ gijswijtGlue 2 2 := by simpa using h3
      exact (List.append_cancel_left this).symm
    rw [show (3 : ℕ) = 2 + 1 by rfl, hEq, hS2]
  have hcurl_32 : 2 ≤ curlingNumber (gijswijtBlock 2 3 ++ gijswijtBlock 2 2) := by
    have hY : copies 2 ([3] ++ gijswijtBlock 2 2) <:+ gijswijtBlock 2 3 ++ gijswijtBlock 2 2 := by
      rw [hB3_eq, hB2_eq]
      refine ⟨[2, 2, 2, 3, 2, 2, 2], ?_⟩
      rfl
    exact le_curling_of_suffix (by omega) (by simp) hY
  -- Now show `t(1, 4) ≤ 7` by counting proper prefixes `T_t^{(1)}` of `B_4^{(2)}`.
  have ht14_le7 : gijswijtBlockIndex 1 4 ≤ 7 := by
    let N := gijswijtBlockIndex 1 4 - 1
    have ht14_1 : 1 ≤ gijswijtBlockIndex 1 4 := by
      have hne : {t | 1 ≤ t ∧ gijswijtBlockLength 1 t = gijswijtFirstOccurrence 1 4}.Nonempty := by
        obtain ⟨t, ht, _, heq⟩ := gijswijtFirstOccurrence_eq_blockLength (by omega : 1 ≤ 1)
          (by omega : 1 ≤ 4)
        exact ⟨t, ht, heq⟩
      exact (Nat.sInf_mem hne).1
    have hT_eq : gijswijtGlueConcat 1 (gijswijtBlockIndex 1 4) = gijswijtBlock 2 4 := by
      have h := gijswijtGlueConcat_blockIndex (m := 1) (n := 4) (by omega) (by omega)
      rwa [blockIndex_add_two (m := 1) (by omega)] at h
    let toFun (f : Fin 3 → Fin 2) : ℕ → ℕ :=
      fun i => if h : 1 ≤ i ∧ i < 4 then (f ⟨i - 1, by omega⟩).val else 0
    have htoFun_le (f : Fin 3 → Fin 2) : ∀ i, 1 ≤ i → i < 4 → toFun f i ≤ 1 := by
      intro i hi1 hiu
      simp only [toFun, hi1, hiu, and_self, ↓reduceDIte]
      exact Nat.lt_succ_iff.mp (f ⟨i - 1, by omega⟩).isLt
    let S_t := Finset.Icc 1 N
    have hmap : ∀ t ∈ S_t, ∃ f : Fin 3 → Fin 2,
        gijswijtGlueConcat 1 t = gijswijtBlockWord 2 4 (toFun f) := by
      intro t ht
      have ht' := Finset.mem_Icc.mp ht
      have hlt : (gijswijtGlueConcat 1 t).length < (gijswijtBlock 2 4).length := by
        rw [← hT_eq]
        exact glueConcat_length_strictMono (by omega) ht'.1 (by omega)
      have hpre : gijswijtGlueConcat 1 t <+: gijswijtBlock 2 4 := by
        obtain ⟨_, _, _, hpref⟩ := block_and_glue (q := 1) (by omega) ht'.1
        rw [hpref]
        exact prefix_mono 2 (by simpa [gijswijtBlock, prefix_length] using hlt.le)
      obtain ⟨a, ha, heq⟩ := (gijswijtGlueConcat_blockWord (m := 1) (u := 4)
        (by omega) (by omega)).1 t ht'.1 hpre hlt
      refine ⟨fun j => ⟨a (j.val + 1), Nat.lt_succ_of_le (ha (j.val + 1) (by omega) (by omega))⟩,
        ?_⟩
      rw [heq]
      unfold gijswijtBlockWord
      congr 1
    let φ (t : ℕ) : Fin 3 → Fin 2 :=
      if h : t ∈ S_t then (hmap t h).choose else fun _ => ⟨0, by omega⟩
    have hφ_inj : Set.InjOn φ S_t := by
      intro t₁ ht₁ t₂ ht₂ heq
      have ht₁' : t₁ ∈ S_t := ht₁
      have ht₂' : t₂ ∈ S_t := ht₂
      have h1 : gijswijtGlueConcat 1 t₁ = gijswijtBlockWord 2 4 (toFun (φ t₁)) := by
        simp only [φ, ht₁', ↓reduceDIte]; exact (hmap t₁ ht₁').choose_spec
      have h2 : gijswijtGlueConcat 1 t₂ = gijswijtBlockWord 2 4 (toFun (φ t₂)) := by
        simp only [φ, ht₂', ↓reduceDIte]; exact (hmap t₂ ht₂').choose_spec
      have hlen : (gijswijtGlueConcat 1 t₁).length = (gijswijtGlueConcat 1 t₂).length := by
        rw [h1, h2, heq]
      have ht₁_mem := Finset.mem_Icc.mp ht₁'
      have ht₂_mem := Finset.mem_Icc.mp ht₂'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := glueConcat_length_strictMono (by omega : 1 ≤ 1) ht₁_mem.1 hlt; omega
      · have := glueConcat_length_strictMono (by omega : 1 ≤ 1) ht₂_mem.1 hgt; omega
    -- Two distinct elements `f0 = (0, 0, 1)` and `f1 = (0, 1, 1)` are not in `S_t.image φ`.
    let f0 : Fin 3 → Fin 2 := ![0, 0, 1]
    let f1 : Fin 3 → Fin 2 := ![0, 1, 1]
    have hf01 : f0 ≠ f1 := by
      intro h; have := congrFun h 1; simp [f0, f1] at this
    have hf0_word : gijswijtBlockWord 2 4 (toFun f0) = gijswijtBlock 2 3 := by
      rw [show (4 : ℕ) = 3 + 1 by rfl, blockWord_succ_eq 2 3 (by omega),
        show (3 : ℕ) = 2 + 1 by rfl, blockWord_succ_eq 2 2 (by omega),
        show (2 : ℕ) = 1 + 1 by rfl, blockWord_succ_eq 2 1 (by omega), gijswijtBlockWord_one]
      simp [toFun, f0, copies]
    have hf1_word : gijswijtBlockWord 2 4 (toFun f1) =
        gijswijtBlock 2 3 ++ gijswijtBlock 2 2 := by
      rw [show (4 : ℕ) = 3 + 1 by rfl, blockWord_succ_eq 2 3 (by omega),
        show (3 : ℕ) = 2 + 1 by rfl, blockWord_succ_eq 2 2 (by omega),
        show (2 : ℕ) = 1 + 1 by rfl, blockWord_succ_eq 2 1 (by omega), gijswijtBlockWord_one]
      simp [toFun, f1, copies]
    have hf0_not : f0 ∉ S_t.image φ := by
      intro hmem
      obtain ⟨t, ht, hft⟩ := Finset.mem_image.mp hmem
      have h1 : gijswijtGlueConcat 1 t = gijswijtBlock 2 3 := by
        rw [← hf0_word, ← hft]; simp only [φ, ht, ↓reduceDIte]; exact (hmap t ht).choose_spec
      have hle := ((gijswijtGlueConcat_iff_prefix (by omega : 1 ≤ 1) _).mpr
        ⟨t, (Finset.mem_Icc.mp ht).1, rfl⟩).2
      rw [h1] at hle
      have h2 : 2 ≤ curlingNumber (gijswijtBlock 2 3) := by
        have hsuf : copies 2 [3] <:+ gijswijtBlock 2 3 := by
          rw [hB3_eq, hB2_eq]; refine ⟨[2, 2, 2, 3, 2, 2, 2, 3, 2, 2, 2], rfl⟩
        exact le_curling_of_suffix (by omega) (by simp) hsuf
      omega
    have hf1_not : f1 ∉ S_t.image φ := by
      intro hmem
      obtain ⟨t, ht, hft⟩ := Finset.mem_image.mp hmem
      have h1 : gijswijtGlueConcat 1 t = gijswijtBlock 2 3 ++ gijswijtBlock 2 2 := by
        rw [← hf1_word, ← hft]; simp only [φ, ht, ↓reduceDIte]; exact (hmap t ht).choose_spec
      have hle := ((gijswijtGlueConcat_iff_prefix (by omega : 1 ≤ 1) _).mpr
        ⟨t, (Finset.mem_Icc.mp ht).1, rfl⟩).2
      rw [h1] at hle
      omega
    have hsub : S_t.image φ ⊆ (Finset.univ : Finset (Fin 3 → Fin 2)) \ {f0, f1} := by
      intro f hf
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨Finset.mem_univ f, ?_⟩
      rintro (rfl | rfl)
      · exact hf0_not hf
      · exact hf1_not hf
    have hcard : N ≤ 6 := by
      calc N = S_t.card := by simp [S_t]
        _ = (S_t.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
        _ ≤ ((Finset.univ : Finset (Fin 3 → Fin 2)) \ {f0, f1}).card := Finset.card_le_card hsub
        _ = 8 - 2 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_pair hf01]; simp
        _ = 6 := by norm_num
    omega
  have hne : {t | 1 ≤ t ∧ gijswijtBlockLength 1 t = gijswijtFirstOccurrence 1 4}.Nonempty := by
    obtain ⟨t, ht, _, heq⟩ := gijswijtFirstOccurrence_eq_blockLength (by omega : 1 ≤ 1)
      (by omega : 1 ≤ 4)
    exact ⟨t, ht, heq⟩
  have ht14 : 1 ≤ gijswijtBlockIndex 1 4 ∧
      gijswijtBlockLength 1 (gijswijtBlockIndex 1 4) = gijswijtFirstOccurrence 1 4 :=
    Nat.sInf_mem hne
  have hle : gijswijtBlockLength 1 (gijswijtBlockIndex 1 4) ≤ gijswijtBlockLength 1 7 := by
    rcases eq_or_lt_of_le ht14_le7 with heq | hlt
    · rw [heq]
    · exact (blockLength_strictMono (by omega) ht14.1 hlt).le
  have h7 := blockLength_seven_lt (m := 1) (by omega)
  omega

/-- **Van de Pol's tower formula for first occurrences.** For every $n \ge 4$ there is a real
number $\alpha$ with $n - 2 < \alpha < n - 1$ such that the first occurrence of $n$ in Gijswijt's
sequence is at position $2^{2^{3^{\cdot^{\cdot^{(n-2)^{\alpha}}}}}}$, a power tower whose bases
are $2, 2, 3, \ldots, n-2$ from the bottom up and whose top exponent is $\alpha$; for $n = 4$ it
is $2^{2^{\alpha}}$.

Source: Levi van de Pol, *The Growth Rate of Gijswijt's Sequence*, Journal of Integer Sequences
28 (2025), Article 25.4.6, Theorem 1 (`jis-2025-25.4.6-thm-1`). -/
public theorem gijswijtFirstOccurrence_tower {n : ℕ} (hn : 4 ≤ n) :
    ∃ α : ℝ, α ∈ Set.Ioo ((n : ℝ) - 2) ((n : ℝ) - 1) ∧
      (gijswijtFirstOccurrence 1 n : ℝ) =
        2 ^ (List.range' 2 (n - 3)).foldr (fun b x => (b : ℝ) ^ x) α := by
  -- Define the tower function `F(α) = 2 ^ (2 ^ (3 ^ ... ^ ((n - 2) ^ α)))`.
  let F : ℝ → ℝ :=
    fun α => (2 : ℝ) ^ (List.range' 2 (n - 3)).foldr
      (fun (b : ℕ) (x : ℝ) => (b : ℝ) ^ x) α
  have hF_cont : Continuous F := by
    have hfold : ∀ l : List ℕ, (∀ b ∈ l, 0 < b) →
        Continuous (fun α : ℝ => l.foldr (fun (b : ℕ) (x : ℝ) => (b : ℝ) ^ x) α) := by
      intro l hl
      induction l with
      | nil => exact continuous_id
      | cons b bs ih =>
        have hb : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hl b (by simp)
        exact Continuous.rpow continuous_const (ih (fun c hc => hl c (by simp [hc])))
          (fun _ => Or.inl hb.ne')
    exact Continuous.rpow continuous_const
      (hfold _ (fun b hb => by rw [List.mem_range'] at hb; omega)) (fun _ => Or.inl (by norm_num))
  -- Natural-number power tower for comparing with `F (n - 2)` and `F (n - 1)`.
  have hfold_nat : ∀ (l : List ℕ) (e : ℕ),
      ((l.foldr (fun b x => b ^ x) e : ℕ) : ℝ) =
        l.foldr (fun (b : ℕ) (x : ℝ) => (b : ℝ) ^ x) (e : ℝ) := by
    intro l e
    induction l with
    | nil => simp
    | cons b bs ih =>
      simp only [List.foldr_cons, Nat.cast_pow, ← Real.rpow_natCast, ih]
  have hF_nat (e : ℕ) :
      ((2 ^ (List.range' 2 (n - 3)).foldr (fun b x => b ^ x) e : ℕ) : ℝ) = F (e : ℝ) := by
    dsimp only [F]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, hfold_nat]
  -- By IVT, it suffices to prove `2 ^ L < gijswijtFirstOccurrence 1 n < 2 ^ U` in `ℕ`.
  let L_nat := (List.range' 2 (n - 3)).foldr (fun b x => b ^ x) (n - 2)
  let U_nat := (List.range' 2 (n - 3)).foldr (fun b x => b ^ x) (n - 1)
  suffices hbounds : 2 ^ L_nat < gijswijtFirstOccurrence 1 n ∧
      gijswijtFirstOccurrence 1 n < 2 ^ U_nat by
    have hlow : F ((n : ℝ) - 2) < (gijswijtFirstOccurrence 1 n : ℝ) := by
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [← hcast, ← hF_nat]
      exact_mod_cast hbounds.1
    have hhigh : (gijswijtFirstOccurrence 1 n : ℝ) < F ((n : ℝ) - 1) := by
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [← hcast, ← hF_nat]
      exact_mod_cast hbounds.2
    have hmem : (gijswijtFirstOccurrence 1 n : ℝ) ∈
        Set.Ioo (F ((n : ℝ) - 2)) (F ((n : ℝ) - 1)) := ⟨hlow, hhigh⟩
    have hivt := intermediate_value_Ioo (by linarith : (n : ℝ) - 2 ≤ (n : ℝ) - 1)
      hF_cont.continuousOn hmem
    obtain ⟨α, hα_mem, hα_eq⟩ := hivt
    refine ⟨α, hα_mem, ?_⟩
    have hF_eq : F α = 2 ^ (List.range' 2 (n - 3)).foldr (fun b x => (b : ℝ) ^ x) α := by
      dsimp only [F]
      congr 1
      suffices ∀ l : List ℕ, l.foldr (fun (b : ℕ) (x : ℝ) => (b : ℝ) ^ x) α =
          List.foldr (fun (b : ℝ) (x : ℝ) => b ^ x) α (do let a ← l; pure (a : ℝ)) from this _
      intro l
      induction l with
      | nil => rfl
      | cons b bs ih => simp [ih]
    rw [← hF_eq, hα_eq]
  -- Handle `n = 4` separately, then `n ≥ 5` uniformly.
  by_cases hn4 : n = 4
  · subst hn4
    have hL4 : L_nat = 4 := by decide
    have hU4 : U_nat = 8 := by decide
    rw [hL4, hU4]
    refine ⟨?_, firstOccurrence_one_four_lt⟩
    have ht14 : 4 ≤ gijswijtBlockIndex 1 4 := by
      have h1 := (gijswijtBlockIndex_estimates (m := 1) (n := 4) (by omega) (by omega)).1
      rw [blockIndex_add_two (m := 1) (by omega)] at h1
      simpa using h1
    have hne : {t | 1 ≤ t ∧ gijswijtBlockLength 1 t = gijswijtFirstOccurrence 1 4}.Nonempty := by
      obtain ⟨t, ht, _, heq⟩ := gijswijtFirstOccurrence_eq_blockLength (by omega : 1 ≤ 1)
        (by omega : 1 ≤ 4)
      exact ⟨t, ht, heq⟩
    have hfo_eq : gijswijtBlockLength 1 (gijswijtBlockIndex 1 4) = gijswijtFirstOccurrence 1 4 :=
      (Nat.sInf_mem hne).2
    rw [← hfo_eq]
    calc 2 ^ 4 ≤ 2 ^ gijswijtBlockIndex 1 4 := Nat.pow_le_pow_right (by omega) ht14
      _ < gijswijtBlockLength 1 (gijswijtBlockIndex 1 4) :=
        blockLength_one_gt_two_pow (by omega)
  · have hn5 : 5 ≤ n := by omega
    have hne_fo : {t | 1 ≤ t ∧ gijswijtBlockLength 1 t = gijswijtFirstOccurrence 1 n}.Nonempty := by
      obtain ⟨t, ht, _, heq⟩ := gijswijtFirstOccurrence_eq_blockLength (by omega : 1 ≤ 1)
        (by omega : 1 ≤ n)
      exact ⟨t, ht, heq⟩
    have hfo_eq : gijswijtBlockLength 1 (gijswijtBlockIndex 1 n) = gijswijtFirstOccurrence 1 n :=
      (Nat.sInf_mem hne_fo).2
    -- Downward induction for `t(m, n)` from `m = n - 3` down to `m = 1`.
    let L (m : ℕ) : ℕ := (List.range' (m + 1) (n - 2 - m)).foldr (fun b x => b ^ x) (n - 2)
    let U (m : ℕ) : ℕ := (List.range' (m + 1) (n - 2 - m)).foldr (fun b x => b ^ x) (n - 1)
    have hL_ge2 (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n - 3) : 2 ≤ L m := by
      have hlen : n - 2 - m = (n - 3 - m) + 1 := by omega
      dsimp only [L]
      rw [hlen, List.range'_succ, List.foldr_cons]
      have hbase : 2 ≤ m + 1 := by omega
      have hexp : 1 ≤ (List.range' (m + 1 + 1) (n - 3 - m)).foldr (fun b x => b ^ x) (n - 2) := by
        clear hlen hbase
        suffices ∀ l : List ℕ, (∀ b ∈ l, 1 ≤ b) →
            1 ≤ l.foldr (fun b x => b ^ x) (n - 2) from
          this _ (fun b hb => by rw [List.mem_range'] at hb; omega)
        intro l hl
        induction l with
        | nil => simp; omega
        | cons b bs ih =>
          simp only [List.foldr_cons]
          exact Nat.one_le_pow _ _ (hl b (by simp))
      calc 2 ≤ m + 1 := by omega
        _ = (m + 1) ^ 1 := (pow_one _).symm
        _ ≤ (m + 1) ^ _ := Nat.pow_le_pow_right (by omega) hexp
    have hL_step (m : ℕ) (hmn : m < n - 3) : L m = (m + 1) ^ L (m + 1) := by
      dsimp only [L]
      rw [show n - 2 - m = (n - 2 - (m + 1)) + 1 by omega, List.range'_succ, List.foldr_cons]
    have hU_step (m : ℕ) (hmn : m < n - 3) : U m = (m + 1) ^ U (m + 1) := by
      dsimp only [U]
      rw [show n - 2 - m = (n - 2 - (m + 1)) + 1 by omega, List.range'_succ, List.foldr_cons]
    -- Lower bound: for `2 ≤ m ≤ n - 3`, `L m + 2 ≤ t(m, n)`.
    have hlow_m : ∀ d, d ≤ n - 5 → L (n - 3 - d) + 2 ≤ gijswijtBlockIndex (n - 3 - d) n := by
      intro d hd
      induction d with
      | zero =>
        simp only [Nat.sub_zero]
        have h1 := (gijswijtBlockIndex_estimates (m := n - 3) (n := n) (by omega) (by omega)).1
        have hidx : gijswijtBlockIndex (n - 3 + 1) n = n := by
          have := blockIndex_add_two (m := n - 3) (by omega)
          rwa [show n - 3 + 3 = n by omega] at this
        rw [hidx] at h1
        have hLtop : L (n - 3) = (n - 2) ^ (n - 2) := by
          dsimp only [L]
          rw [show n - 2 - (n - 3) = 1 by omega, show n - 3 + 1 = n - 2 by omega]
          simp
        have hge2 : 2 ≤ n - 3 := by omega
        have hL2 : 2 ≤ L (n - 3) := hL_ge2 (n - 3) (by omega) le_rfl
        have hmul : 2 * L (n - 3) ≤ (n - 3) * (n - 2) ^ (n - 2) := by
          rw [hLtop]; exact Nat.mul_le_mul_right _ hge2
        rw [show n - 3 + 1 = n - 2 by omega] at h1
        omega
      | succ d ih =>
        let m := n - 3 - (d + 1)
        have hm2 : 2 ≤ m := by omega
        have hmn : m < n - 3 := by omega
        have hm1_eq : m + 1 = n - 3 - d := by omega
        have hih := ih (by omega)
        rw [← hm1_eq] at hih
        have h1 := (gijswijtBlockIndex_estimates (m := m) (n := n) (by omega) (by omega)).1
        have hpow : (m + 1) ^ L (m + 1) ≤ (m + 1) ^ (gijswijtBlockIndex (m + 1) n - 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hmul : 2 * L m ≤ m * (m + 1) ^ (gijswijtBlockIndex (m + 1) n - 2) := by
          rw [hL_step m hmn]
          exact Nat.mul_le_mul hm2 hpow
        have hLm2 := hL_ge2 m (by omega) (by omega)
        change L m + 2 ≤ gijswijtBlockIndex m n
        omega
    have ht1_low : L 1 ≤ gijswijtBlockIndex 1 n := by
      have h2 := hlow_m (n - 5) le_rfl
      rw [show n - 3 - (n - 5) = 2 by omega] at h2
      have h1 : 2 ^ (gijswijtBlockIndex 2 n - 2) ≤ gijswijtBlockIndex 1 n := by
        simpa [one_mul] using (gijswijtBlockIndex_estimates (m := 1) (n := n)
          (by omega) (by omega)).1
      rw [hL_step 1 (by omega)]
      have hL2_eq : L (1 + 1) = L 2 := rfl
      rw [hL2_eq]
      exact (Nat.pow_le_pow_right (by omega) (by omega)).trans h1
    -- Upper bound: for `2 ≤ m ≤ n - 3`, `t(m, n) ≤ U m`.
    have hhigh_m : ∀ d, d ≤ n - 5 → gijswijtBlockIndex (n - 3 - d) n ≤ U (n - 3 - d) := by
      intro d hd
      induction d with
      | zero =>
        simp only [Nat.sub_zero]
        have hstrict := (gijswijtBlockIndex_estimates (m := n - 3) (n := n)
          (by omega) (by omega)).2.2 (by omega)
        have hidx : gijswijtBlockIndex (n - 3 + 1) n = n := by
          have := blockIndex_add_two (m := n - 3) (by omega)
          rwa [show n - 3 + 3 = n by omega] at this
        rw [hidx, show n - 3 + 1 = n - 2 by omega] at hstrict
        have hUtop : U (n - 3) = (n - 2) ^ (n - 1) := by
          dsimp only [U]
          rw [show n - 2 - (n - 3) = 1 by omega, show n - 3 + 1 = n - 2 by omega]
          simp
        rw [hUtop]; omega
      | succ d ih =>
        let m := n - 3 - (d + 1)
        have hm2 : 2 ≤ m := by omega
        have hmn : m < n - 3 := by omega
        have hm1_eq : m + 1 = n - 3 - d := by omega
        have hih := ih (by omega)
        rw [← hm1_eq] at hih
        have h1 := (gijswijtBlockIndex_estimates (m := m) (n := n) (by omega) (by omega)).2.1
        have hUpos : 1 ≤ U (m + 1) := by
          have := hL_ge2 (m + 1) (by omega) (by omega)
          have hLU : L (m + 1) ≤ U (m + 1) := by
            dsimp only [L, U]
            suffices ∀ l : List ℕ, (∀ b ∈ l, 1 ≤ b) →
                l.foldr (fun b x => b ^ x) (n - 2) ≤ l.foldr (fun b x => b ^ x) (n - 1) from
              this _ (fun b hb => by rw [List.mem_range'] at hb; omega)
            intro l hl
            induction l with
            | nil => simp; omega
            | cons b bs ih' =>
              simp only [List.foldr_cons]
              exact Nat.pow_le_pow_right (hl b (by simp)) (ih' (fun c hc => hl c (by simp [hc])))
          omega
        have hpow : (m + 1) ^ (gijswijtBlockIndex (m + 1) n - 1) + 1 ≤ (m + 1) ^ U (m + 1) := by
          have hstep1 : (m + 1) ^ (gijswijtBlockIndex (m + 1) n - 1) ≤ (m + 1) ^ (U (m + 1) - 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hstep2 : (m + 1) ^ (U (m + 1) - 1) + 1 ≤ (m + 1) ^ U (m + 1) := by
            have hpow_eq : (m + 1) ^ U (m + 1) = (m + 1) ^ (U (m + 1) - 1) * (m + 1) := by
              conv_lhs => rw [show U (m + 1) = (U (m + 1) - 1) + 1 by omega]
              rw [pow_succ]
            have hp1 : 1 ≤ (m + 1) ^ (U (m + 1) - 1) := Nat.one_le_pow _ _ (by omega)
            rw [hpow_eq]; nlinarith
          omega
        change gijswijtBlockIndex m n ≤ U m
        rw [hU_step m hmn]
        exact h1.trans hpow
    have ht2_high : gijswijtBlockIndex 2 n ≤ U 2 := by
      have h := hhigh_m (n - 5) le_rfl
      rwa [show n - 3 - (n - 5) = 2 by omega] at h
    have hU2_ge : 81 ≤ U 2 := by
      -- Since `n ≥ 5`, `U 2 ≥ 3 ^ 4 = 81`.
      have hU_ge_pow : ∀ d, d ≤ n - 5 → 3 ^ 4 ≤ U (n - 3 - d) := by
        intro d hd
        induction d with
        | zero =>
          simp only [Nat.sub_zero]
          have hUtop : U (n - 3) = (n - 2) ^ (n - 1) := by
            dsimp only [U]
            rw [show n - 2 - (n - 3) = 1 by omega, show n - 3 + 1 = n - 2 by omega]
            simp
          rw [hUtop]
          exact (Nat.pow_le_pow_left (by omega : 3 ≤ n - 2) 4).trans
            (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ n - 1))
        | succ d ih =>
          let m := n - 3 - (d + 1)
          have hih := ih (by omega)
          rw [show n - 3 - (d + 1) = m from rfl, hU_step m (by omega)]
          have hm1_eq : m + 1 = n - 3 - d := by omega
          rw [← hm1_eq] at hih
          calc 3 ^ 4 ≤ 2 ^ 7 := by norm_num
            _ ≤ 2 ^ U (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            _ ≤ (m + 1) ^ U (m + 1) := Nat.pow_le_pow_left (by omega) _
      have h := hU_ge_pow (n - 5) le_rfl
      rwa [show n - 3 - (n - 5) = 2 by omega] at h
    have ht1_high : gijswijtBlockIndex 1 n + 35 ≤ U 1 := by
      have h1 : gijswijtBlockIndex 1 n ≤ 2 ^ (gijswijtBlockIndex 2 n - 1) + 1 :=
        (gijswijtBlockIndex_estimates (m := 1) (n := n) (by omega) (by omega)).2.1
      have hU1 : U 1 = 2 ^ U 2 := hU_step 1 (by omega)
      have hpow1 : 2 ^ (gijswijtBlockIndex 2 n - 1) ≤ 2 ^ (U 2 - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hpow2 : 2 ^ (U 2 - 1) + 36 ≤ 2 ^ U 2 := by
        have hpow_eq : 2 ^ U 2 = 2 ^ (U 2 - 1) * 2 := by
          conv_lhs => rw [show U 2 = (U 2 - 1) + 1 by omega]
          rw [pow_succ]
        have : 36 ≤ 2 ^ (U 2 - 1) := by
          calc 36 ≤ 2 ^ 6 := by norm_num
            _ ≤ 2 ^ (U 2 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      omega
    have ht1_ge7 : 7 ≤ gijswijtBlockIndex 1 n := by
      have hL2 := hlow_m (n - 5) le_rfl
      rw [show n - 3 - (n - 5) = 2 by omega] at hL2
      have hL2_ge : 2 ≤ L 2 := hL_ge2 2 (by omega) (by omega)
      have hL1_ge : 4 ≤ L 1 := by
        rw [hL_step 1 (by omega)]
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ L 2 := Nat.pow_le_pow_right (by omega) hL2_ge
      -- Even stronger: `L 2 ≥ 3 ^ 3 = 27`, so `L 1 ≥ 2 ^ 27 ≥ 7`.
      have hL2_ge3 : 3 ≤ L 2 := by
        have hlen : n - 2 - 2 = (n - 5) + 1 := by omega
        dsimp only [L]
        rw [hlen, List.range'_succ, List.foldr_cons]
        have hexp : 1 ≤ (List.range' 4 (n - 5)).foldr (fun b x => b ^ x) (n - 2) := by
          suffices ∀ l : List ℕ, (∀ b ∈ l, 1 ≤ b) →
              1 ≤ l.foldr (fun b x => b ^ x) (n - 2) from
            this _ (fun b hb => by rw [List.mem_range'] at hb; omega)
          intro l hl
          induction l with
          | nil => simp; omega
          | cons b bs ih' => simp only [List.foldr_cons]; exact Nat.one_le_pow _ _ (hl b (by simp))
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ _ := Nat.pow_le_pow_right (by omega) hexp
      have hL1_ge8 : 8 ≤ L 1 := by
        rw [hL_step 1 (by omega)]
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ L 2 := Nat.pow_le_pow_right (by omega) hL2_ge3
      omega
    have hL_eq : L_nat = L 1 := by
      dsimp only [L_nat, L]; rw [show n - 2 - 1 = n - 3 by omega]
    have hU_eq : U_nat = U 1 := by
      dsimp only [U_nat, U]; rw [show n - 2 - 1 = n - 3 by omega]
    rw [← hfo_eq, hL_eq, hU_eq]
    constructor
    · exact (Nat.pow_le_pow_right (by omega) ht1_low).trans_lt
        (blockLength_one_gt_two_pow (by omega))
    · -- Use Lemma 20 with `Mseq`: `β^{(1)}(t) < Mseq t * 2^(t - 1) < 2^35 * 2^(t - 1) ≤ 2^(U 1)`.
      have h20 := gijswijtBlockLength_div_lt Mseq Mseq_seven (fun k hk => Mseq_succ hk)
        (m := 1) (u := gijswijtBlockIndex 1 n) (by omega) ht1_ge7
      have hM_lt := Mseq_lt (gijswijtBlockIndex 1 n) ht1_ge7
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (gijswijtBlockIndex 1 n - 1) := by positivity
      have hcast : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
      rw [hcast, div_lt_iff₀ hpos] at h20
      have hreal : (gijswijtBlockLength 1 (gijswijtBlockIndex 1 n) : ℝ) < (2 : ℝ) ^ (U 1) := by
        calc (gijswijtBlockLength 1 (gijswijtBlockIndex 1 n) : ℝ)
            < Mseq (gijswijtBlockIndex 1 n) * (2 : ℝ) ^ (gijswijtBlockIndex 1 n - 1) := h20
          _ < (2 : ℝ) ^ 35 * (2 : ℝ) ^ (gijswijtBlockIndex 1 n - 1) :=
            mul_lt_mul_of_pos_right hM_lt hpos
          _ = (2 : ℝ) ^ (35 + (gijswijtBlockIndex 1 n - 1)) := by rw [← pow_add]
          _ ≤ (2 : ℝ) ^ (U 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact_mod_cast hreal

end MetaMathlibExt
